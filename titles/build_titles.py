#!/usr/bin/env python3
"""Films and television programmes from Wikidata -> 256 title files for the ClarityTV guide's colours.

Weekly (.github/workflows/titles.yml). The apps colour a guide's programmes by kind (Films, Series, Sport…) and type
(Comedy, Crime…) with their own rules; a programme whose title, channel and description say nothing stays grey. These
files let the app look the TITLE up: is it a film or a television programme, from which year, with which genres. The app
turns that into a kind and type with the same table it already uses for everything else (assets/guide_types.json in the
app's repo) — the mapping is not done here, so there is one table and nothing here to keep equal with it.

No Worker, no key, no user data: the app reads one small static file by a hash of the title, from epg.claritytv.app (R2
bucket claritytv-epg), as it reads the guide's own buckets. Wikidata is CC0. The queries run on QLever, a public Wikidata
mirror (query.wikidata.org times out at 60 s on these sets). QLever's public instance stops every query at 30 s, and a
TSV answer cut at 30 s still arrives as HTTP 200 (measured 2 Dec: 150,718 of 357,638 rows) — so each pull is small
(one label language, one property), uses QLever's fast "@en@rdfs:label" form, and is checked against a COUNT of the same
pattern; a short pull is retried, then the whole build is refused.

Output, in d/t/ (the workflow uploads the files to t/<build>/ — each build its own folder, since a file's genre numbers
point into its own build's genres.json.gz — and stamp.json last, to t/stamp.json, which the daily guide build copies into
the manifest as `titles`; the apps read only the build the manifest names):
  <xx>.json.gz   {title key: [[film?1:0, year or 0, [genre index, …]], …]}  — xx = FNV-1a(key) & 0xff, as the guide's buckets
  genres.json.gz ["action film", "comedy film", …]  — the genre names the indexes point at (English labels, sorted)
  stamp.json     {"generated", "titles", "keys", "entries", "genres", "bytes"}
Title key, the same in both apps: lower case; a trailing "(1984)" off; a leading "the " off; only a-z and 0-9 kept.
"""
import collections, datetime, gzip, io, json, os, re, sys, time, urllib.parse, urllib.request

ENDPOINT = os.environ.get('WIKIDATA_SPARQL', 'https://qlever.dev/api/wikidata')
UA = 'ClarityTV-guide-titles/1.1 (+https://github.com/ICHlMOKU/static-data; weekly static build)'
OUT = sys.argv[1] if len(sys.argv) > 1 else 'd/t'
MAX_PER_KEY = 40          # "Big Brother" is ~50 things; past this a title is too ambiguous to colour anyway
PAUSE_S = 5               # between pulls: one query at a time on a public mirror
MIN_TITLES = 400000       # 2 Dec: 357,638 films with an English label alone — under this the pull went wrong

PREFIX = ('PREFIX wd: <http://www.wikidata.org/entity/> PREFIX wdt: <http://www.wikidata.org/prop/direct/> '
          'PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> PREFIX skos: <http://www.w3.org/2004/02/skos/core#> ')

SETS = (   # (film?, root class, class taken away, the properties that date it)
    (1, 'Q11424', 'Q193977', ('P577',)),            # film, not music video; publication date
    (0, 'Q15416', 'Q1983062', ('P580', 'P577')),    # television program, not episode; start time, else publication
)
# Labels in English AND "mul" (the 1984 Ghostbusters and Ghostbusters II carry theirs only under "mul"), and the English
# and "mul" aliases.
LABELS = (('en', 'rdfs:label'), ('mul', 'rdfs:label'), ('en', 'skos:altLabel'), ('mul', 'skos:altLabel'))


def key_of(title):
    s = title.lower()
    s = re.sub(r'\s*\((19|20)[0-9][0-9]\)\s*$', '', s)   # ASCII digits, as Dart's \d and the Apple TV's [0-9]
    s = re.sub(r'^the\s+', '', s)
    return re.sub(r'[^a-z0-9]', '', s)


def bucket_of(k):                     # FNV-1a & 0xff over the UTF-8 bytes — the guide's buckets (build.yml)
    h = 0x811c9dc5
    for ch in k.encode():
        h ^= ch
        h = (h * 0x01000193) & 0xffffffff
    return format(h & 0xff, '02x')


def post(query):
    body = urllib.parse.urlencode({'query': PREFIX + query}).encode()
    req = urllib.request.Request(ENDPOINT, data=body, headers={
        'User-Agent': UA, 'Accept': 'text/tab-separated-values', 'Content-Type': 'application/x-www-form-urlencoded'})
    with urllib.request.urlopen(req, timeout=120) as r:
        return io.TextIOWrapper(r, encoding='utf-8').read().split('\n')


def pull(select, where):
    """Every row of SELECT `select` WHERE {`where`}, without the header — checked whole against a COUNT, three tries."""
    for attempt in range(3):
        time.sleep(PAUSE_S * (attempt + 1))
        try:
            want = int(literal(post(f'SELECT (COUNT(*) AS ?n) WHERE {{ {{ SELECT {select} WHERE {{ {where} }} }} }}')[1]))
            time.sleep(PAUSE_S)
            rows = [r.split('\t') for r in post(f'SELECT {select} WHERE {{ {where} }}')[1:] if r.strip()]
            if len(rows) == want:
                return rows
            print(f'  short pull: {len(rows)} of {want} rows (try {attempt + 1})', file=sys.stderr)
        except Exception as e:  # noqa: BLE001 — logged, retried, then the build is refused
            print(f'  pull failed (try {attempt + 1}): {e}', file=sys.stderr)
    raise SystemExit(f'Wikidata pull failed three times — nothing published:\n  {select} WHERE {{ {where} }}')


def literal(cell):
    """A TSV cell's text: "Ghostbusters"@mul -> Ghostbusters; "1984"^^<…int> -> 1984; empty -> ''."""
    cell = cell.strip()
    m = re.match(r'^"(.*)"(?:@[\w-]+|\^\^<[^>]+>)?$', cell, re.S)
    return (m.group(1) if m else cell).replace('\\"', '"').replace('\\t', ' ').replace('\\n', ' ')


def year_of(cell):
    m = re.match(r'^"?(-?\d{1,4})-', cell.strip())     # "1984-06-08T00:00:00Z"^^<…dateTime>
    y = int(m.group(1)) if m else 0
    return y if 1880 <= y <= 2100 else 0


def read_set(film, root, minus, dates):
    """item -> [film, year, set(genre item)]; key -> set(item); genre item -> English name."""
    of = f'?item wdt:P31/wdt:P279* wd:{root} .'
    gone = {r[0] for r in pull('?item', f'{of} ?item wdt:P31/wdt:P279* wd:{minus} .')}
    items, labels = {}, collections.defaultdict(set)
    for lang, pred in LABELS:
        rows = pull('?item ?lab', f'{of} ?item @{lang}@{pred} ?lab .')
        for item, lab in ((r[0], literal(r[1])) for r in rows if len(r) > 1):
            k = key_of(lab)
            if item in gone or len(k) < 2:
                continue
            items.setdefault(item, [film, 0, set()])
            labels[k].add(item)
        print(f'  {root} {lang} {pred}: {len(rows)} rows', flush=True)
    for prop in dates:                                   # the earliest year any of them gives
        for item, d in ((r[0], r[1]) for r in pull('?item ?d', f'{of} ?item wdt:{prop} ?d .') if len(r) > 1):
            y, it = year_of(d), items.get(item)
            if it and y and (not it[1] or y < it[1]):
                it[1] = y
    for item, g in ((r[0], r[1]) for r in pull('?item ?g', f'{of} ?item wdt:P136 ?g .') if len(r) > 1):
        if item in items:
            items[item][2].add(g)
    names = {r[0]: literal(r[1]).strip().lower()
             for r in pull('DISTINCT ?g ?gl', f'{of} ?item wdt:P136 ?g . ?g @en@rdfs:label ?gl .') if len(r) > 1}
    print(f'{"films" if film else "television"}: {len(items)} titles, {len(gone)} taken away', flush=True)
    return items, labels, names


def main():
    items, labels, names = {}, collections.defaultdict(set), {}
    for film, root, minus, dates in SETS:
        i, l, n = read_set(film, root, minus, dates)
        for item, v in i.items():                        # in both sets (a TV film): the film wins, as the set order
            items.setdefault(item, v)
        for k, its in l.items():
            labels[k] |= its
        names.update(n)

    genres = sorted({names[g] for v in items.values() for g in v[2] if g in names})
    index = {g: i for i, g in enumerate(genres)}
    shards = collections.defaultdict(dict)
    entries = 0
    for k, its in labels.items():
        rows = sorted({(items[i][0], items[i][1], tuple(sorted({index[names[g]] for g in items[i][2] if g in names})))
                       for i in its}, key=lambda r: (-r[1], r[0], r[2]))[:MAX_PER_KEY]
        shards[bucket_of(k)][k] = [[f, y, list(gs)] for f, y, gs in rows]
        entries += len(rows)

    os.makedirs(OUT, exist_ok=True)
    total = 0
    for b in (format(i, '02x') for i in range(256)):
        raw = json.dumps(shards.get(b, {}), separators=(',', ':'), ensure_ascii=False).encode()
        with gzip.open(f'{OUT}/{b}.json.gz', 'wb', compresslevel=9) as f:
            f.write(raw)
        total += os.path.getsize(f'{OUT}/{b}.json.gz')
    with gzip.open(f'{OUT}/genres.json.gz', 'wb', compresslevel=9) as f:
        f.write(json.dumps(genres, separators=(',', ':'), ensure_ascii=False).encode())
    stamp = {'generated': datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'),
             'titles': len(items), 'keys': len(labels), 'entries': entries, 'genres': len(genres), 'bytes': total}
    with open(f'{OUT}/stamp.json', 'w') as f:
        json.dump(stamp, f)
    print(json.dumps(stamp))
    if len(items) < MIN_TITLES:   # never publish a cliff (the workflow also compares with what is live)
        raise SystemExit(f'only {len(items)} titles — refusing')


if __name__ == '__main__':
    main()
