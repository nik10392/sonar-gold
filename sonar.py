#!/usr/bin/env python3
"""SONAR | Gold fundamentals only • Python 3.11+
Windows: python -m pip install yfinance tzdata
python sonar.py --setup       generate an unguessable ntfy.sh topic locally
Subscribe to that topic in ntfy, then run:
python sonar.py --test        max-priority seven-factor snapshot, even when quiet
python sonar.py --check       read feeds, show coverage, no push or state changes
python sonar.py --self-test   offline simulated tests
python sonar.py               max-priority breaking scorecards, checks every 60 seconds
python sonar.py --once        one weekday scan; notify on breaking triggers only, then exit
For GitHub Actions set NTFY_TOPIC (and optional NTFY_TOKEN) as secrets.
Keep sonar-state.json across runs for duplicate suppression and pending retries.
Never upload local config, state, keys or personal inputs to the repository.

Local files beside script: sonar-config.json, sonar-state.json, optional inputs.json.
Environment variables override config. Protect these files. Never share the topic.
An unreserved ntfy topic is accessible to anyone knowing its name. Use a reserved
topic and NTFY_TOKEN for access controls. No brokerage credentials or orders.

Free public feeds only. Install Python 3.11+ and run:
python -m pip install yfinance tzdata
python sonar.py --test --topic sonar-gold-test
--topic overrides the saved topic for this process only. For normal use, run
--setup and subscribe to the random topic. This is a personal, unofficial tool.
Only one copy should run at a time. No paid APIs or market credentials.
Forex Factory JSON/XML supplies a weekly schedule (hourly cache). An event
requires a published actual, or a matched investingLive result headline. No
schedule-only pushes. Fed monetary RSS is primary. War/OPEC+ items require
matched reporting across investingLive and another publisher; heuristic matching
can miss or misclassify events. Check source links. RSS and yfinance can lag.
Yahoo GLD share price is context only. SPDR tonnage is the flow vote.
A Treasury result requires a published high yield, and scoring needs a verified
pre-close WI quote. The optional local inputs.json supports free manually entered
WGC net purchase figures and WI snapshots; no feed is assumed for unavailable data.
No automated FedWatch probabilities. Quiet Fed and CB votes default to zero.
Oil defaults to zero if either quote is unavailable or the pair is too far apart.
Default CL=F is a continuous proxy and may jump on rollover. Set STRICT_WTI
to "1" to require a named contract instead.

SCORING DEFAULTS (adjust these if your trading definitions differ)
Gold-positive signs: falling TNX, falling dollar, rising VIX, net GLD additions,
positive central bank net tonnes. Fed factor = sign of the sum of one vote per
US print/auction for 60 minutes when available. Higher unemployment votes +1. Other selected above-consensus prints
vote -1. Unchanged prints vote zero. No oil override or a 0 to 1.5 bp auction
tail votes zero when verified. Daily DFII10 and S&P are diagnostic context.
T1 = mean(rates, DXY, Fed/data/auctions), T2 = mean(risk/VIX, oil/geopolitics),
T3 = mean(GLD, central banks). Overall = 50/30/20, unless T1 and T2 oppose.
No partial reweighting. A question mark means missing. Signals are heuristic.
Quote context up to 36 hours, or 96 hours across a weekend. Older than
180 s is labelled context, never an independent price trigger. TNX/WTI must
be within 24 hours of each other for the oil override. An already exceeded threshold
on startup counts once. Print/news/auction catch-up and retry horizon 15 min.
Weekday ChatGPT briefings are due at 14:30, 18:00 and 22:45 IST, with independent
post_asia, pre_ny and post_ny state keys and 90-minute catch-up windows.
Post-Asia compares the prior weekday's actual Post-NY wrap; the evening
briefings retain their original comparison sequence. No new breaking triggers.
Cloud snapshots stay silent. ChatGPT alone publishes scheduled reports.
Use --check after changing integrations. GitHub scheduling is best effort.

OPTIONAL LOCAL DATA. Only use known, verified values. Replace historical
examples with the latest observations. WI yields are percentages keyed by CUSIP.
inputs.json example (omit any unavailable key):
{"central_banks":{"at":"2026-11-30T00:00:00Z","net_tonnes":12},
 "wi":{"CUSIP":{"at":"2026-12-24T17:59:55Z","yield_pct":4.201}}}
"""
import argparse, csv, io, json, os, re, secrets, sys, time
import xml.etree.ElementTree as ET
from datetime import datetime as DT, timezone, timedelta
from decimal import Decimal as D
from fractions import Fraction as F
from pathlib import Path
from urllib.request import Request, urlopen, build_opener, HTTPRedirectHandler
from urllib.parse import quote, urlsplit
from email.utils import parsedate_to_datetime
from concurrent.futures import ThreadPoolExecutor, as_completed
from zoneinfo import ZoneInfo

ROOT = Path(__file__).resolve().parent
CFG, STATE = ROOT/'sonar-config.json', ROOT/'sonar-state.json'
IST = timezone(timedelta(hours=5, minutes=30), 'IST')
NY = ZoneInfo('America/New_York')
UTC = timezone.utc
SYMS = ['^TNX','DX-Y.NYB','^VIX','^GSPC','CL=F','GLD']
FED = 'https://www.federalreserve.gov/feeds/press_monetary.xml'
TREAS = 'https://www.treasurydirect.gov/TA_WS/securities/'
FF = 'https://nfs.faireconomy.media/ff_calendar_thisweek.xml'
GLD = 'https://api.spdrgoldshares.com/api/v1/historical-archive?product=gld&exchange=NYSE&lang=en'
REAL_XML='https://home.treasury.gov/resource-center/data-chart-center/interest-rates/pages/xml?data=daily_treasury_real_yield_curve&field_tdr_date_value='
FRED = 'https://fred.stlouisfed.org/graph/fredgraph.csv?id=DFII10'
LIVE='https://investinglive.com/feed/news'
WORLD='https://feeds.bbci.co.uk/news/world/rss.xml'
BUSINESS='https://feeds.bbci.co.uk/news/business/rss.xml'
FFJSON=FF.replace('.xml','.json')

C = json.loads(CFG.read_text(encoding='utf-8-sig')) if CFG.exists() else {}
def opt(k): return os.environ.get(k) or C.get(k,'')
def log(*args): print(DT.now(IST).isoformat(timespec='seconds'), *args, flush=True)
def save(path, data):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,ensure_ascii=False,indent=2),encoding='utf8')
    if os.name!='nt': tmp.chmod(0o600)
    tmp.replace(path)
def stamp(s):
    d = DT.fromisoformat(str(s))
    if d.tzinfo is None: raise ValueError('timezone required')
    return d.timestamp()
def clock(t): return DT.fromtimestamp(t,IST).strftime('%d %b %H:%M IST')
def fresh(t,now,age):
    return 0 <= now-t <= age
def weekday(t): return DT.fromtimestamp(t,IST).weekday()<5
def sign(n): return int(n>0)-int(n<0)
def avg(seq):
    return None if not seq or None in seq else sum(map(F,seq))/len(seq)
class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self,*a,**kw): return None
class FeedError(ValueError):
    pass

def reason(exc):
    if isinstance(exc,FeedError): return str(exc)[:260]
    if hasattr(exc,'code'): return f'HTTP {exc.code}'
    return type(getattr(exc,'reason',exc)).__name__

def fetch(url,token='',body=None,*,timeout=12,binary=False,accept='*/*'):
    if not url.startswith('https://'): raise ValueError('HTTPS required')
    headers={'User-Agent':'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36 SONAR/2.1',
             'Accept':accept,'Accept-Language':'en-US,en;q=0.9','Accept-Encoding':'identity'}
    if url.startswith('https://api.spdrgoldshares.com/'):
        headers['Referer']='https://www.spdrgoldshares.com/'
    if token: headers['Authorization']='Bearer '+token
    if body is not None: headers['Content-Type']='application/json'
    req=Request(url,data=body,headers=headers)
    op=build_opener(NoRedirect).open if token or body else urlopen
    with op(req,timeout=timeout) as r:
        raw=r.read(16000001)
        if len(raw)>16000000: raise FeedError('response exceeds 16 MB')
        if not raw.strip(): raise FeedError('empty response')
        return raw if binary else raw.decode('utf-8-sig',errors='replace')

def topic():
    val=opt('NTFY_TOPIC')
    if not re.fullmatch(r'[A-Za-z0-9_-]{10,64}',val):
        raise SystemExit('Configure NTFY_TOPIC or run --setup first')
    return val
def quote_time(t):
    if hasattr(t,'timestamp'): return t.timestamp()
    try:
        value=float(t)
        return value/1000 if value>1e11 else value
    except (ValueError,TypeError): return stamp(t)

def positive(v):
    try:
        n=D(str(v))
        return n.is_finite() and n>0
    except ArithmeticError: return False

def yahoo(sym):
    import yfinance as yf
    s=(opt('WTI_CONTRACT') or sym) if sym=='CL=F' else sym
    if sym=='CL=F' and s!=sym and not re.fullmatch(r'CL[FGHJKMNQUVXZ]\d{2}\.NYM',s):
        raise ValueError('invalid WTI contract')
    ticker=yf.Ticker(s)
    try:
        bars=ticker.history(period='1d',interval='1m',prepost=True,auto_adjust=False,timeout=18)
    except Exception:
        bars=None
    m=ticker.history_metadata or {}
    if m.get('symbol',s)!=s: raise FeedError('Yahoo symbol mismatch')
    candidates=[]
    if positive(m.get('regularMarketPrice')) and m.get('regularMarketTime') is not None:
        try: candidates.append((quote_time(m['regularMarketTime']),m['regularMarketPrice'],'regular'))
        except (ValueError,TypeError): pass
    if bars is not None and not bars.empty:
        closes=bars['Close'].dropna()
        if len(closes) and positive(closes.iloc[-1]):
            candidates.append((closes.index[-1].timestamp(),float(closes.iloc[-1]),'minute'))
    # For equities an after-hours move is relative to the just-completed close.
    # A pre-open close from yesterday still uses yesterday's previous close.
    candidates=[x for x in candidates if x[0]<=time.time()+60]
    prev=next((m[k] for k in ('previousClose','chartPreviousClose') if positive(m.get(k))),None)
    if candidates and prev:
        t,price,source=max(candidates,key=lambda x:x[0])
        if source=='minute' and sym=='GLD' and candidates[0][2]=='regular' and t>candidates[0][0]:
            local=DT.fromtimestamp(t,NY)
            if local.hour<9 or (local.hour==9 and local.minute<30) or local.hour>=16:
                prev=candidates[0][1]
    else:
        # Never manufacture a timestamp from a daily candle's midnight label.
        if not candidates: raise FeedError('no timestamped Yahoo price')
        t,price,source=max(candidates,key=lambda x:x[0])
        history=ticker.history(period='1mo',interval='1d',auto_adjust=False,timeout=16)
        older=[float(v) for d,v in history['Close'].dropna().items()
               if d.date()<DT.fromtimestamp(t,NY).date() and positive(v)]
        if not older: raise FeedError('no prior Yahoo close')
        prev=older[-1]
    return dict(at=DT.fromtimestamp(t,UTC).isoformat(),price=price,previous=prev,
                contract=s,baseline_contract=s,source=source)

def iso_day(value):
    s=str(value).strip().strip('"')
    if re.match(r'^\d{4}-\d\d-\d\d',s): return DT.fromisoformat(s[:10]).date().isoformat()
    if re.fullmatch(r'\d{5}(?:\.\d+)?',s):
        return (DT(1899,12,30)+timedelta(days=int(float(s)))).date().isoformat()
    for fmt in ('%d-%b-%Y','%d-%b-%y','%m/%d/%Y','%m/%d/%y','%Y/%m/%d','%d %b %Y','%b %d, %Y','%Y%m%d'):
        try: return DT.strptime(s,fmt).date().isoformat()
        except ValueError: pass
    raise ValueError('date')

def xlsx_rows(raw):
    from zipfile import ZipFile
    with ZipFile(io.BytesIO(raw)) as z:
        if sum(x.file_size for x in z.infolist())>96000000:
            raise FeedError('oversized workbook')
        strings=[]
        if 'xl/sharedStrings.xml' in z.namelist():
            for node in ET.fromstring(z.read('xl/sharedStrings.xml')).findall('{*}si'):
                strings.append(''.join(n.text or '' for n in node.iterfind('.//{*}t')))
        for sheet in z.namelist():
            if not re.fullmatch(r'xl/worksheets/sheet\d+\.xml',sheet): continue
            yield None
            with z.open(sheet) as f:
                for _,row in ET.iterparse(f,events=('end',)):
                    if row.tag.split('}')[-1]!='row': continue
                    fields=[]
                    for cell in row.findall('{*}c'):
                        i=0
                        for ch in re.match('[A-Z]*',cell.get('r',''))[0]:
                            i=i*26+ord(ch)-64
                        if i>512: continue
                        if i: fields.extend(['']*max(0,i-1-len(fields)))
                        val=cell.findtext('{*}v','')
                        if cell.get('t')=='s' and val: val=strings[int(val)]
                        if cell.get('t')=='inlineStr':
                            val=''.join(n.text or '' for n in cell.iterfind('.//{*}t'))
                        fields.append(val)
                    row.clear()
                    yield fields

def holdings_rows(raw):
    if raw.startswith(b'PK'):
        yield from xlsx_rows(raw)
        return
    if raw.lstrip().startswith((b'%PDF',b'<',b'\xd0\xcf')):
        raise FeedError('expected SPDR XLSX/CSV, received PDF, HTML or legacy binary')
    text=raw.decode('utf-16' if raw.startswith((b'\xff\xfe',b'\xfe\xff')) else 'utf-8-sig',errors='replace')
    if text.lstrip().startswith(('{','[')):
        obj=json.loads(text)
        if isinstance(obj,dict): obj=obj.get('data',obj.get('results',[]))
        if obj and isinstance(obj[0],dict):
            yield list(obj[0])
            for rec in obj: yield [rec.get(k,'') for k in obj[0]]
        return
    sample=next((line for line in text.splitlines() if 'tonne' in line.lower()),'')
    delim=max([',','\t',';'],key=sample.count)
    yield from csv.reader(io.StringIO(text),delimiter=delim)

def parse_holdings(raw):
    vals={}
    col=None
    datecol=0
    for row in holdings_rows(raw):
        if row is None: col=None; datecol=0; continue
        if not row: continue
        if col is None or 'tonne' in str(row).lower():
            names=[re.sub('[^a-z]','',str(v).lower()) for v in row]
            match=next((i for i,v in enumerate(names) if ('tonne' in v or 'metricton' in v)
                        and not any(x in v for x in ('change','flow','delta','perday'))),None)
            if match is not None:
                col=match
                datecol=next((i for i,v in enumerate(names) if v in ('date','asofdate','tradedate','navdate')),datecol)
                continue
        if col is None or len(row)<=max(col,datecol): continue
        try:
            date=iso_day(row[datecol])
            val=D(re.sub(r'[,\s]','',str(row[col])))
            if val.is_finite() and 1<val<10000: vals[date]=val
        except (ValueError,ArithmeticError): continue
    return pair_delta(vals,'SPDR tonnes')+[str(vals[max(vals)])]

def pair_delta(vals,label):
    days=sorted(vals)
    if len(days)<2: raise FeedError(label+' needs two dated observations')
    a,b=days[-2:]
    return [b,str(vals[b]-vals[a])]

def fred_csv(text):
    vals={}
    for row in csv.reader(io.StringIO(text)):
        if len(row)<2: continue
        try:
            n=D(row[1].strip())
            if n.is_finite(): vals[iso_day(row[0])]=n
        except (ValueError,ArithmeticError): pass
    return pair_delta(vals,'DFII10')

def treasury_real(text):
    vals={}
    for item in ET.fromstring(text).iterfind('.//{*}properties'):
        fields={c.tag.split('}')[-1].upper():c.text for c in item}
        try:
            n=D(fields.get('TC_10YEAR') or fields.get('BC_10YEAR') or '')
            if n.is_finite(): vals[iso_day(fields.get('NEW_DATE') or fields.get('DATE'))]=n
        except (ValueError,ArithmeticError): pass
    return pair_delta(vals,'Treasury 10Y real')

def daily(url):
    errors=[]
    if url==GLD:
        for target in (GLD, GLD.split('?')[0]):
            try:
                return parse_holdings(fetch(target,timeout=20,binary=True,accept='application/vnd.openxmlformats-officedocument.spreadsheetml.sheet,text/csv,*/*'))
            except Exception as e: errors.append(reason(e))
    else:
        today=DT.now(NY).date()
        try:
            return fred_csv(fetch(FRED+'&cosd='+str(today-timedelta(days=45)),timeout=22,accept='text/csv,*/*'))
        except Exception as e: errors.append(reason(e))
        try:
            dt='all' if today.timetuple().tm_yday<10 else str(today.year)
            result=treasury_real(fetch(REAL_XML+dt,timeout=16,accept='application/xml,*/*'))
            log('DFII10 unavailable, using Treasury 10Y real yield',result[0])
            return result+['US Treasury real curve']
        except Exception as e: errors.append(reason(e))
    raise FeedError(' / '.join(errors))

def local_values():
    path=ROOT/'inputs.json'
    if not path.exists(): return {}
    raw=json.loads(path.read_text(encoding='utf-8-sig'))
    return {k:raw[k] for k in ('wi','central_banks','v2') if k in raw}
def auction_rows(text):
    from html.parser import HTMLParser
    class Table(HTMLParser):
        def __init__(self):
            super().__init__()
            self.rows=[]; self.cells=[]; self.parts=[]
        def handle_starttag(self,tag,attrs):
            if tag=='tr': self.cells=[]
            if tag in ('td','th'): self.parts=[]
        def handle_data(self,s): self.parts.append(s)
        def handle_endtag(self,tag):
            if tag in ('td','th'): self.cells.append(''.join(self.parts).strip())
            if tag=='tr' and self.cells: self.rows.append(self.cells)
    if text.lstrip().startswith('<'):
        table=Table()
        table.feed(text)
        for i,row in enumerate(table.rows):
            if any(v.lower()=='cusip' for v in row):
                return [dict(zip(row,r)) for r in table.rows[i+1:] if len(r)==len(row)]
        raise FeedError('TreasuryDirect returned HTML without an auction table')
    try: rows=json.loads(text)
    except ValueError: raise FeedError('unrecognized Treasury response')
    if isinstance(rows,dict):
        for k in ('data','results','securities','items'):
            if k in rows: rows=rows[k]; break
        else:
            if 'cusip' in {k.lower() for k in rows}: rows=[rows]
    if not isinstance(rows,list): raise FeedError('auction records missing')
    return rows

def parse_auctions(text,day):
    rows=auction_rows(text)
    out=[]
    valid=False
    for row in rows:
        if not isinstance(row,dict): continue
        r={re.sub('[^a-z0-9]','',k.lower()):str(v).strip() for k,v in row.items() if v is not None}
        def field(*keys): return next((r[k] for k in keys if r.get(k)),'')
        rawdate=field('competitiveauctionclosedate','auctiondate')
        if not rawdate: continue
        try: dated=iso_day(rawdate)
        except ValueError: continue
        valid=True
        if dated!=str(day): continue
        term=field('originalsecurityterm','securityterm','securitytermyear')
        match=re.fullmatch(r'(10|30)(?:[\s-]*(?:years?|yrs?))?(?:\s+(?:note|bond))?',term,re.I)
        if not match: continue
        term=int(match[1])
        if field('securitytype','type').lower()!=('note' if term==10 else 'bond'): continue
        if any(field(k).lower() in ('yes','y','true','1') for k in ('inflationprotected','inflationindexed','floatingrate')): continue
        if 'tips' in field('securitydescription').lower(): continue
        high=field('highyield').rstrip('%')
        cusip=field('cusip')
        if not cusip or not re.fullmatch(r'-?\d+(?:\.\d+)?',high): continue
        raw=field('competitiveauctionclosetime','competitiveclosingtime','competitiveclosetime').upper().replace('.','')
        raw=re.sub(r'\s+E[DS]?T$','',raw).strip()
        for fmt in ('%I:%M %p','%H:%M:%S','%H:%M','%I:%M%p','%I:%M:%S %p','%I:%M:%S%p'):
            try:
                t=DT.combine(day,DT.strptime(raw,fmt).time(),NY)
                break
            except ValueError: pass
        else:
            log('Treasury close time unknown',cusip)
            continue
        out.append(dict(cusip=cusip,term=term,at=t.isoformat(),high_pct=high,
                        btc=field('bidtocoverratio') or '?',source=TREAS+'auctioned'))
    if rows and not valid: raise FeedError('no recognized auction date column')
    return out

def auctions(now):
    day=DT.fromtimestamp(now,NY).date()
    errors=[]
    query=f'search?dateFieldName=auctionDate&startDate={day}&endDate={day}&pagesize=100&pagenum=0&format=json'
    for path in (query,'auctioned'):
        try:
            return parse_auctions(fetch(TREAS+path,timeout=15,accept='application/json,text/html,*/*'),day)
        except Exception as exc: errors.append(reason(exc))
    raise FeedError(' / '.join(errors))

def fed():
    out=[]
    for x in ET.fromstring(fetch(FED)).findall('.//item'):
        title=x.findtext('title','')
        if not re.search(r'FOMC statement|policy action|federal funds|discount rate|emergency|swap lines|monetary policy action|Federal Open Market Committee statement',title,re.I): continue
        if re.search(r'minutes|schedule|transcript|preview',title,re.I): continue
        link=x.findtext('link','')
        out.append(dict(id=link,at=parsedate_to_datetime(x.findtext('pubDate')).isoformat(),kind='fed',
                        headline=title,verified=True,breaking=True,primary=True,sources=[link]))
    return out
def family(title):
    title=re.sub(r'non[- ]?farm (?:employment change|payrolls?)','NFP',title,flags=re.I)
    for rx,name in [(r'core PCE','Core PCE'),(r'\bNFP\b','NFP'),(r'unemployment rate','Unemployment Rate'),
                    (r'ISM.*(?:services|non.manufacturing)','ISM Services PMI'),
                    (r'ISM.*manufacturing','ISM Manufacturing PMI'),
                    (r'\bCPI\b','CPI'),(r'\bPPI\b','PPI'),
                    (r'federal funds rate|fomc statement|fed rate decision','Fed rate decision')]:
        if re.search(rx,title,re.I): return name
def ff():
    try:
        raw=json.loads(fetch(FFJSON))
        if not isinstance(raw,list) or not raw: raise ValueError('calendar unavailable')
    except Exception:
        raw=[]
        for x in ET.fromstring(fetch(FF)).findall('.//event'):
            r={a.tag:(a.text or '').strip() for a in x}
            try:
                d=DT.strptime(r['date']+' '+r['time'],'%m-%d-%Y %I:%M%p').replace(tzinfo=NY)
            except (KeyError,ValueError): continue
            r['date']=d.isoformat()
            raw.append(r)
    return [r for r in raw if r.get('country')=='USD' and family(r.get('title','')) and r.get('date')]
def rss(url):
    items=[]
    for item in ET.fromstring(fetch(url)).findall('.//item'):
        try:
            title=' '.join(item.findtext('title','').split())
            t=parsedate_to_datetime(item.findtext('pubDate')).timestamp()
            link=item.findtext('link','').strip()
            if title and link.startswith('https://'): items.append((title,t,link))
        except (ValueError,TypeError,OverflowError): continue
    if not items: raise ValueError('no dated RSS items')
    return items
OPINION=r'\b(opinion|analysis|forecasting|prediction|expects?|preview|rumou?r|might|could|outlook|what to expect|likely|unconfirmed|denies|speculation|proposes)\b|\?'
def result_rows(schedule,headlines,now):
    rows=[]
    for r in schedule:
        if not isinstance(r,dict): continue
        try: t=stamp(r['date'])
        except (KeyError,ValueError): continue
        if not fresh(t,now,3600): continue
        name=family(r['title'])
        if not name: continue
        if r.get('actual') not in (None,'','-'):
            rows.append(dict(at=r['date'],name=name+' '+r['title'],actual=r['actual'],
                             forecast=r.get('forecast'),source=FFJSON))
            continue
        for title,pt,url in headlines:
            if not t-30<=pt<=t+900 or not fresh(pt,now,3600): continue
            if re.search(OPINION,title,re.I) or not re.search(r'\b(?:US|USA|United States)\b',title.replace('U.S.','US'),re.I): continue
            if family(title)!=name or name=='Fed rate decision': continue
            if name in ('CPI','PPI') and ('core' in r['title'].lower())!=('core' in title.lower()): continue
            # Only compare an explicit actual and consensus in the same headline.
            m=re.search(r'(?<![\w.])([+-]?\d+(?:\.\d+)?[%KMB]?)\s*(?:(?:m/m|y/y|mom|yoy)\s*)?vs\.?\s*([+-]?\d+(?:\.\d+)?[%KMB]?)\s*(?:expected|exp\b|consensus|forecast)',title,re.I)
            if m:
                rows.append(dict(at=DT.fromtimestamp(pt,UTC).isoformat(),name=name,
                                 actual=m[1],forecast=m[2],source=url))
                break
    return rows
def corroborated(live,other,now,window=900):
    out=[]
    for title,t,url in live:
        if not fresh(t,now,window) or re.search(OPINION,title,re.I): continue
        for second,t2,url2 in other:
            if not fresh(t2,now,window) or re.search(OPINION,second,re.I): continue
            # Only the retrospective briefing may search beyond the existing
            # 15-minute alert horizon; require closely timed corroboration.
            if window>900 and abs(t-t2)>900: continue
            # Require same event type and actors. Never infer a gold direction.
            def both(rx): return all(re.search(rx,s,re.I) for s in (title,second))
            actors=[a for a in ('iran','israel','russia','ukraine','lebanon','gaza','yemen','syria','china','taiwan','pakistan','india','hormuz') if both(r'\b'+a+r'\b')]
            kind=None
            if both(r'\bOPEC') and both(r'output|production|supply'):
                kind='opec+'
                actions=['cut','rais|increas|boost','extend','unchanged|hold']
            elif len(actors)>=2:
                kind='war'
                actions=['ceasefire agreed|agree.{0,15}ceasefire','invad|invasion','strikes|attack[s ]|bombard','declares war']
            if not kind: continue
            action=next((i for i,rx in enumerate(actions) if both(rx)),None)
            if action is None: continue
            key=kind+str(action)+','.join(actors)+str(int(max(t,t2)//3600))
            out.append(dict(id=key,kind=kind,verified=True,breaking=True,
                            at=DT.fromtimestamp(max(t,t2),UTC).isoformat(),
                            headline=title,sources=[url,url2]))
            break
    return out
def oil(w,y):
    if w is None or y is None: return None
    if w>D('1.5') and y>0: return -1
    if w>0 and y<0: return 1
    return None
def auction_score(tail):
    if tail is None: return None
    return -1 if tail>D('1.5') else 1 if tail<0 else 0
def weighted(f):
    a,b,c=avg(f[:3]),avg(f[3:5]),avg(f[5:])
    total=None if None in (a,b,c) else (5*a+3*b+2*c)/10
    return a,b,c,total
def verdict(f):
    a,b,c,total=weighted(f)
    if a is not None and b is not None and a*b<0:
        return 'MIXED / CHOPPY — Wait for confirmation'
    if total is None: return 'INCOMPLETE • no total'
    return ('BULLISH' if total>0 else 'BEARISH' if total<0 else 'NEUTRAL')+f' {float(total):+.3f}'
def change(q,now):
    t=stamp(q['at'])
    weekend=DT.fromtimestamp(t,NY).weekday() in (4,5,6) and DT.fromtimestamp(now,NY).weekday() in (5,6,0,1)
    if not -60<=now-t<=(96 if weekend else 36)*3600: return None
    if not positive(q['price']) or not positive(q['previous']): return None
    p,b=D(str(q['price'])),D(str(q['previous']))
    if b<=0 or p<=0: return None
    return (p-b)*100/b
def edge(symbol,p):
    if symbol=='^VIX': return int(p>10)
    return sign(p) if abs(p)>D('2.5') else 0
def number(x):
    m=re.fullmatch(r'([+-]?[\d.]+)\s*([KMB%]?)',str(x).strip().upper().replace(',',''))
    if not m: return None
    return D(m[1])*{'K':1000,'M':10**6,'B':10**9}.get(m[2],1),m[2]=='%'
def release_rule(name):
    if re.search(r'preview|forecast|expectation|ex food and energy prices index level',name,re.I): return None
    if re.search(r'unemployment rate',name,re.I): return 1
    if re.search(r'\b(CPI|PPI|NFP)\b|inflation rate|core PCE|non.?farm payrolls|ISM (?:non.manufacturing|manufacturing|services) (?:PMI|index)|(?:Fed|FOMC|Federal Reserve) (?:interest |funds )?rate decision',name,re.I):
        return -1
    return None
def surprise(r):
    mult=release_rule(r['name'])
    a,b=number(r['actual']),number(r.get('forecast'))
    if mult and a and b and a[1]==b[1]: return mult*sign(a[0]-b[0])
def news_ok(r):
    if r.get('kind') not in ('war','opec+','fed') or r.get('verified') is not True or r.get('breaking') is not True: return False
    if re.search(r'\b(opinion|analysis|forecast|predicts?|prediction|preview|rumou?r|could|may|might|editorial|outlook)\b',r['headline'],re.I): return False
    hosts={urlsplit(x).hostname.removeprefix('www.') for x in r['sources'] if x.startswith('https://') and urlsplit(x).hostname}
    return len(hosts)>=2 or (len(hosts)==1 and r.get('primary') is True)
# SONAR V2: scheduled analysis is a silent audit. ChatGPT owns publication.
V2_WEIGHTS = {
    'easing': (25,20,25,5,5,10,10), 'hawkish': (25,20,30,10,5,5,5),
    'shock': (20,15,10,5,30,15,5), 'crisis': (15,25,10,10,10,25,5)
}
V2_AGES = {'gc':60, 'spot':60, 'usd':120, 'two':120, 'ten':120, 'tips':300, 'policy':300}
V2_WINDOWS = {'CPI':(15,15), 'NFP':(15,15), 'PCE':(15,10), 'ISM':(5,10), 'auction':(5,5)}

def v2_decision(inputs, now):
    """Verified inputs only. Seven signed factors: real, USD, policy, supply,
    geo/oil, liquidity, structural. An absent institutional feed is never flat."""
    regime=inputs.get('regime','unknown')
    gaps=[]
    for name,limit in V2_AGES.items():
        q=inputs.get(name) or {}
        try:
            if (not q.get('source') or not q.get('intraday') or
                not D(str(q.get('value'))).is_finite() or
                not fresh(quote_time(q['at']),now,limit)):
                gaps.append(name)
        except (ArithmeticError,ValueError,KeyError,TypeError,OverflowError):
            gaps.append(name)
    for name in ('open','same_contract','liquid','calendar_verified','news_verified'):
        if inputs.get(name) is not True: gaps.append(name)
    if regime=='crisis' or inputs.get('hard_veto'): gaps.append('risk veto')
    result=dict(regime=regime, gaps=gaps, decision='STAND ASIDE', score=None, conflict=None)
    if gaps: return result
    for event in inputs.get('events',[]):
        minutes=(event['at']-now)/60
        lead,lag=V2_WINDOWS.get(event['kind'],(30,15))
        if event['kind']=='FOMC':
            if minutes<=30 and (not event.get('end') or now<=event['end']+900):
                gaps.append('FOMC'); return result
        elif -lag<=minutes<=lead:
            gaps.append(event['kind']); return result
        if 0<minutes<=30 or event.get('unresolved'):
            inputs={**inputs,'wait':True}
    result['decision']='WAIT FOR CONFIRMATION'
    factors=inputs.get('factors') or []
    if (regime not in V2_WEIGHTS or len(factors)!=7 or
        any(type(x) not in (float,int) or x not in (-1,-.5,0,.5,1) for x in factors)):
        gaps.append('regime or factors'); return result
    parts=[w*x for w,x in zip(V2_WEIGHTS[regime],factors)]
    score=sum(parts)
    gross=sum(map(abs,parts))
    conflict=(gross-abs(score))/gross if gross else 0
    result.update(score=score,conflict=conflict,lower_conviction=conflict>=.25)
    if conflict>=.70: result['decision']='STAND ASIDE'
    elif conflict<.50 and not inputs.get('wait'):
        label='BULLISH' if score>0 else 'BEARISH'
        result['decision']='NEUTRAL' if abs(score)<35 else ('STRONG ' if abs(score)>=65 else '')+label
    return result

def v2_audit(state,data,now,window):
    key=window[0]
    history=state.setdefault('v2',{})
    old=history.get(key,{})
    # Local input is optional. Public proxies cannot certify intraday TIPS.
    inputs=dict((data.get('bridge') or {}).get('v2') or {})
    if inputs.get('slot')!=key or not fresh(quote_time(inputs.get('cutoff',0)),now,60):
        inputs={}
    for symbol,name in [('DX-Y.NYB','usd'),('^TNX','ten')]:
        q=data.get(symbol) or {}
        if name not in inputs and positive(q.get('price')):
            inputs[name]=dict(at=q.get('at'),value=q['price'],source=symbol,intraday=q.get('source')=='minute')
    report=v2_decision(inputs,now)
    item=dict(first=old.get('first',now),last=now,checks=old.get('checks',0)+1,
              channel='ChatGPT only',latest=report,feed_gaps=state.get('scan_gaps',[]))
    item['initial']=old.get('initial',report)
    history[key]=item
    for expired in sorted(history)[:-30]: del history[expired]
    log('V2 silent audit',key,item['checks'],report['decision'],'gaps',','.join(report['gaps']))

def v2_tests():
    now=stamp('2026-12-28T14:30:00+05:30')
    assert all(sum(w)==100 for w in V2_WEIGHTS.values())
    sample={k:dict(at=now,source='fixture',intraday=True,value=1) for k in V2_AGES}
    sample.update(regime='easing',factors=[1]*7,open=True,liquid=True,same_contract=True,
                  calendar_verified=True,news_verified=True)
    def check(**kw): return v2_decision({**sample,**kw},now)['decision']
    assert check()=='STRONG BULLISH' and check(regime='hawkish',factors=[-1]*7)=='STRONG BEARISH'
    assert check(factors=[1,1,-1,-1,-1,-1,-1])=='STAND ASIDE'
    assert check(factors=[0]*7)=='NEUTRAL' and check(regime='crisis')=='STAND ASIDE'
    assert check(factors=[None]*7)=='WAIT FOR CONFIRMATION'
    for k in V2_AGES:
        assert check(**{k:{**sample[k],'at':now-V2_AGES[k]-1}})=='STAND ASIDE'
    for k in ('same_contract','liquid','calendar_verified','open','news_verified'):
        assert check(**{k:False})=='STAND ASIDE'
    for k in (*V2_WINDOWS,'FOMC'):
        assert check(events=[dict(at=now,kind=k)])=='STAND ASIDE'
    assert check(events=[dict(at=now+1200,kind='CPI')])=='WAIT FOR CONFIRMATION'
    assert check(events=[dict(at=now-3600,kind='FOMC',end=now-300)])=='STAND ASIDE'
    for hour,minute,label,key in BRIEFING_SLOTS:
        t=DT.fromtimestamp(now,IST).replace(hour=hour,minute=minute).timestamp()
        window=briefing_slot(t)
        assert window[2]==key and briefing_slot(t-1) is None
        state={}
        for k in V2_AGES: sample[k]['at']=t
        v2_audit(state,{},t,window)
        v2_audit(state,{'bridge':{'v2':dict(sample,slot=window[0],cutoff=t)}},t,window)
        only,=state['v2'].values()
        assert only['checks']==2 and only['initial']['score'] is None and only['latest']['score']==100
    print('SONAR V2 offline gates, slots and retry checks passed.')



def scan_gaps(state,data,now):
    gaps=[]
    for symbol in SYMS:
        q=data.get(symbol) or {}
        try:
            valid=(positive(q.get('price')) and positive(q.get('previous')) and
                   fresh(quote_time(q['at']),now,120 if symbol != "GLD" else 86400))
        except (KeyError,TypeError,ValueError,OverflowError): valid=False
        if not valid: gaps.append(symbol)
    for name in ('fed','auctions','live','world','business'):
        if name not in data: gaps.append(name)
    cache=state.get('cache',{})
    for name in ('FF','real','holdings'):
        entry=cache.get(name)
        if not entry or not entry[1] or not fresh(entry[0],now,3600):
            gaps.append(name)
        elif name=='real' and entry[1][0]!=DT.fromtimestamp(now,NY).date().isoformat():
            gaps.append(name)
    return gaps

def readfeeds(state,now,check):
    cache=state.setdefault('cache',{})
    tasks={'bridge':local_values,'fed':fed,'auctions':lambda:auctions(now),
           'live':lambda:rss(LIVE),'world':lambda:rss(WORLD),'business':lambda:rss(BUSINESS)}
    for s in SYMS: tasks[s]=lambda s=s:yahoo(s)
    attempts=state.setdefault('attempts',{})
    for k,fn in [('holdings',lambda:daily(GLD)),('real',lambda:daily(FRED)),('FF',ff)]:
        if check or (briefing_slot(now) and (k in state.get('scan_gaps',[]) or not state.get('scan_slot')==briefing_slot(now)[0])) or (now-cache.get(k,[0])[0]>3600 and now-attempts.get(k,0)>900):
            attempts[k]=now
            tasks[k]=fn
    data={}
    with ThreadPoolExecutor(max_workers=12) as pool:
        futures={pool.submit(fn):k for k,fn in tasks.items()}
        for task in as_completed(futures):
            k=futures[task]
            try:
                value=task.result()
                if k in ('holdings','real','FF'): cache[k]=[now,value]
                else: data[k]=value
                if check and k not in SYMS:
                    if k=='auctions' and not value: log('auctions OK - no published nominal 10Y/30Y results today (NY)')
                    elif k in ('holdings','real'): log(k,'OK',value[0], 'change',value[1], 'tonnes' if k=='holdings' else 'percentage points')
                    else: log(k,'OK',len(value),'items')
            except Exception as e:
                log(k,'feed error',reason(e))
                if k in cache: log(k,'last cached observation',cache[k][1][0] if cache[k][1] else 'none')
    schedule=cache.get('FF',[0,[]])[1]
    live=data.get('live',[])
    data['calendar']=result_rows(schedule,live,now)
    data.setdefault('fed',[]).extend(corroborated(live,data.get('world',[])+data.get('business',[]),now))
    if check:
        for r in schedule:
            if isinstance(r,dict): log('FF',r['title'],r['date'],'forecast',r.get('forecast'))
    return data
def evaluate(state,data,now,check=False,*,snapshot=False,details=None):
    bridge_data=data.get('bridge',{})
    changes,times,prices={},{},{}
    events=[]
    marks=state.setdefault('marks',{})
    seen=state.setdefault('seen',{})
    votes=state.setdefault('votes',{})
    for k in list(seen):
        if now-seen[k]>172800: del seen[k]
    for k in list(votes):
        if not fresh(votes[k][0],now,3600): del votes[k]
    def add(key,t,text,link):
        if weekday(t) and fresh(t,now,900) and key not in seen:
            events.append((key,t,text,link))
    for s in SYMS:
        q=bridge_data.get('quotes',{}).get(s,data.get(s))
        if not q: continue
        try:
            if s=='CL=F' and opt('STRICT_WTI')=='1' and q.get('contract')=='CL=F':
                if check: log('WTI needs a named contract in strict mode')
                continue
            if s=='CL=F' and (not q.get('contract') or q['contract']!=q.get('baseline_contract')):
                log('WTI benchmark mismatch'); continue
            p=change(q,now)
            if p is None:
                if check: log(s,'outside context window or invalid',q.get('at'),q.get('price'),'prior',q.get('previous'))
                continue
            t=stamp(q['at'])
            changes[s],times[s]=p,t
            prices[s]={'price':str(q['price']),'previous':str(q['previous']),
                       'day_change':str(p),'at':t}
            recent=fresh(t,now,180)
            if check: log(s,clock(t),f'{p:+.4f}%', 'recent' if recent else 'context only',f'age {max(0,int((now-t)/60))} min')
            if not recent: continue
            if s not in ('CL=F','^VIX') or not weekday(t): continue
            day=str(DT.fromtimestamp(t,NY).date())
            marker=[day,q.get('contract',s),edge(s,p)]
            if marker!=marks.get(s) and marker[2]:
                key=f'{s}:{t}:{marker[2]}'
                label='continuous proxy' if s=='CL=F' and q.get('contract')=='CL=F' else q.get('contract',s)
                add(key,t,f'{s} {p:+.3f}% vs previous close ({label})',
                    'https://finance.yahoo.com/quote/'+quote(s,safe='')+'/')
            marks[s]=marker
        except Exception as e: log(s,'invalid quote',type(e).__name__)
    for group,rows in [('release',bridge_data.get('releases',[])+data.get('calendar',[])),
                       ('auction',bridge_data.get('auctions',[])+data.get('auctions',[])),
                       ('news',bridge_data.get('news',[])+data.get('fed',[]))]:
        local=set()
        for r in rows:
            try:
                t=stamp(r['at'])
                if not weekday(t) or not fresh(t,now,3600): continue
                if group=='release':
                    if not release_rule(r['name']) or r.get('actual') in ('',None): continue
                    key='data:'+r['name'].lower().strip()+':'+str(DT.fromtimestamp(t,NY).date())
                    text=f'{r["name"]} {r["actual"]} vs {r.get("forecast") or "n/a"} forecast'
                    score=surprise(r)
                    url=r['source']
                elif group=='auction':
                    if r['term'] not in (10,30): continue
                    key='auction:'+r['cusip']+':'+str(DT.fromtimestamp(t,NY).date())
                    wi=bridge_data.get('wi',{}).get(r['cusip'])
                    tail=None
                    if wi and r.get('high_pct') is not None and 0<t-stamp(wi['at'])<=60:
                        tail=(D(str(r['high_pct']))-D(str(wi['yield_pct'])))*100
                    score=auction_score(tail)
                    text=f'{r["term"]}Y auction • high {r.get("high_pct","?")}% • BTC {r.get("btc","?")} • '
                    text+=f'tail {tail:+f} bp' if tail is not None else 'tail unavailable'
                    url=r['source']
                else:
                    if not news_ok(r): continue
                    key='news:'+str(r['id'])
                    text=r['headline'][:210]
                    url='\n'.join(r['sources'][:2])
                    score=None
                if key in local or not url.startswith('https://'): continue
                local.add(key)
                if score is not None: votes[key]=[t,score]
                add(key,t,text,url)
            except Exception as e: log(group,'invalid record',type(e).__name__)
    def cached(k):
        try:
            date,delta=state['cache'][k][1][:2]
            if 0<=(DT.fromtimestamp(now,NY).date()-DT.fromisoformat(date).date()).days<=5:
                return sign(D(delta))
        except (KeyError,ValueError,IndexError): pass
    def direction(s,mult=1): return mult*sign(changes[s]) if s in changes else None
    # Design defaults: concurrent releases each vote once, with 60-minute expiry.
    # A tie gives 0. Slower DFII10 and equities are context, not extra votes.
    fedvotes=[v[1] for v in votes.values()]
    cb=0
    cb_report=False
    try:
        bank=bridge_data.get('central_banks')
        if bank and fresh(stamp(bank['at']),now,100*86400):
            tonnes=D(str(bank['net_tonnes']))
            if tonnes.is_finite():
                cb=sign(tonnes)
                cb_report=True
    except Exception: log('invalid reserve input')
    oil_synced=('CL=F' in changes and '^TNX' in changes
                and abs(times['CL=F']-times['^TNX'])<=24*3600)
    override=(oil(changes['CL=F'],changes['^TNX']) or 0) if oil_synced else 0
    # An empty event window contributes 0 without redistributing its weight.
    factors=[direction('^TNX',-1),direction('DX-Y.NYB',-1),sign(sum(fedvotes)),
             direction('^VIX'),override,cached('holdings'),cb]
    labels=['Rates','DXY','Fed','Risk','Oil','GLD','CB']
    line=' '.join(k+{None:'?',0:'0',-1:'−',1:'+'}[v] for k,v in zip(labels,factors))
    summary=verdict(factors)+'\n'+line
    older=[s for s in ('^TNX','DX-Y.NYB','^VIX','CL=F') if s in times and not fresh(times[s],now,180)]
    if older: summary+='\nDelayed context: '+', '.join(s+' '+clock(times[s]) for s in older)
    if override==1: summary+='\nOil STRONGLY BULLISH (+1)'
    if override==-1: summary+='\nOil BEARISH (−1)'
    if snapshot:
        defaults=[]
        if not fedvotes: defaults.append('Fed')
        if not oil_synced: defaults.append('Oil')
        if not cb_report: defaults.append('CB')
        holdings_date=state['cache']['holdings'][1][0] if factors[5] is not None else None
        if details is not None:
            details.update(factors=factors,prices=prices,at=now,
                           fed_votes=fedvotes,oil_synced=oil_synced,
                           holdings=state['cache']['holdings'][1][:3] if holdings_date else None,
                           central_banks=str(tonnes) if cb_report else None)
        return events,scorecard(factors,now,defaults,{s:times[s] for s in older},holdings_date)
    if check:
        log(summary)
        missing=[k for k,v in zip(labels,factors) if v is None]
        if missing: log('Missing votes:',', '.join(missing))
        if not cb_report: log('CB neutral (0) - no current reserve input')
        if not fedvotes: log('Fed neutral (0) - no scored release or auction in past 60 minutes')
        if not oil_synced: log('Oil neutral (0) - WTI or TNX unavailable or timestamps over 24 hours apart')
        log('Daily context', {k:v[1] for k,v in state.get('cache',{}).items() if k!='FF'})
        log('Optional local inputs',list(bridge_data))
        log('FF calendar only unless actuals are published or RSS has an explicit matching print.')
    return events,summary

def scorecard(f,now,defaults,delayed,holdings_date):
    total=weighted(f)[3]
    result=verdict(f)
    mixed=result.startswith('MIXED')
    signals={1:'🟢 Bullish',-1:'🔴 Bearish',0:'⚪ Neutral',None:'— Missing'}
    if mixed:
        heading='🟠 MIXED / CHOPPY'
        why='Rates and risk conflict. Wait for confirmation.'
    elif total is None:
        heading='⚠️ INCOMPLETE'
        why='Missing data prevents a full score.'
    else:
        heading=signals[sign(total)].split()[0]+' '+result
        drivers=[('Lower yields','Higher yields'),('A weaker dollar','A stronger dollar'),
                 ('Fed and data signals','Fed and data signals'),('Higher volatility','Lower volatility'),
                 ('Rising oil and falling yields','Rising oil and yields'),
                 ('GLD inflows','GLD outflows'),('Central bank buying','Central bank selling')]
        why='No net pressure on gold.'
        if total:
            driver=next(pair[0 if total>0 else 1] for pair,v in zip(drivers,f) if v==sign(total))
            why=driver+(' may support gold.' if total>0 else ' may weigh on gold.')
    # Magnitude of the signed weighted sum, never a probability.
    strength='Strength unavailable'
    if total is not None:
        n=int(abs(float(total))*10+0.5)
        strength='█'*n+'░'*(10-n)+f'  {abs(float(total)):.0%}'
        if mixed: strength+=f' · {float(total):+.3f} (overridden)'
    lines=[f'**{heading}**  ',strength,'','**Trading Takeaway** — '+why,'',clock(now),'',
           '| Factor | Gold | Score |','|---|---|---:|']
    for name,v in zip(('US 10Y','DXY','Fed/data','VIX','Oil','GLD','Central banks'),f):
        score={1:'+1',-1:'-1',0:'0',None:'?'}[v]
        lines.append(f'| {name} | {signals[v]} | {score} |')
    if defaults: lines.extend(['','Neutral defaults: '+', '.join(defaults)])
    if holdings_date: lines.extend(['','GLD as of '+holdings_date])
    if delayed:
        labels={'^TNX':'10Y','DX-Y.NYB':'DXY','^VIX':'VIX','CL=F':'WTI'}
        today=DT.fromtimestamp(now,IST).date()
        stamps={}
        for symbol,t in delayed.items():
            dt=DT.fromtimestamp(t,IST)
            label=dt.strftime('%H:%M' if dt.date()==today else '%d %b %H:%M')
            stamps.setdefault(label,[]).append(labels.get(symbol,symbol))
        lines.extend(['','Delayed: '+' · '.join('/'.join(names)+' '+t for t,names in stamps.items())+' IST'])
    return '\n'.join(lines)

def breaking_card(card,lines,links):
    body,sep,tail=card.partition('\n\nDelayed: ')
    footer=sep+tail
    msg=body+'\n\n'+'  \n'.join(lines)
    for link in links:
        if len((msg+'\n\n'+link+footer).encode('utf8'))<=4000:
            msg+='\n\n'+link
    return msg+footer

BRIEFING_SLOTS=((14,30,'Post-Asia / Early London Briefing','post_asia'),
                (18,0,'Pre-NY Session Briefing','pre_ny'),
                (22,45,'Post-NY Session Wrap','post_ny'))
BRIEFING_FACTOR_NAMES=('US 10Y','DXY','Fed/data','VIX','Oil','GLD','Central banks')

def briefing_slot(now):
    """Weekdays, at or after the requested IST time; retry for 90 minutes."""
    if not weekday(now): return None
    dt=DT.fromtimestamp(now,IST)
    for hour,minute,label,key in reversed(BRIEFING_SLOTS):
        due=dt.replace(hour=hour,minute=minute,second=0,microsecond=0)
        if fresh(due.timestamp(),now,90*60):
            return due.isoformat(timespec='minutes'),label,key
    return None

def migrate_briefings(state):
    """Preserve existing delivered-slot markers and evening comparison state."""
    legacy=state.get('last_briefing') or {}
    try:
        dt=DT.fromisoformat(legacy['slot']).astimezone(IST)
        for hour,minute,_,key in BRIEFING_SLOTS:
            if key!='post_asia' and (dt.hour,dt.minute)==(hour,minute):
                if legacy['slot']>(state.get(key) or {}).get('slot',''):
                    state[key]=legacy.copy()
    except (KeyError,TypeError,ValueError): pass

def expected_post_ny(now):
    day=DT.fromtimestamp(now,IST).date()-timedelta(days=1)
    while day.weekday()>4: day-=timedelta(days=1)
    return DT.combine(day,DT.min.time(),IST).replace(hour=22,minute=45)

def post_asia_baseline(state,now):
    expected=expected_post_ny(now)
    candidate=state.get('post_ny') or {}
    # Never substitute pre-NY, Post-Asia, an old wrap from the wrong weekday,
    # or a simulated/manual test for the previous scheduled Post-NY snapshot.
    if candidate.get('slot')==expected.isoformat(timespec='minutes'):
        return candidate,expected
    return None,expected

def remember_macro_news(state,data,now):
    """Archive only verified news for retrospective briefings, never alerts."""
    history=state.setdefault('macro_headlines',{})
    horizon=7*86400
    for key,row in list(history.items()):
        if not fresh(row['at'],now,horizon): del history[key]
    rows=list(data.get('fed',[]))+list(data.get('bridge',{}).get('news',[]))
    # Overnight RSS context can be older than a breaking alert's 15 minutes.
    # This list is private to the retrospective briefing, never evaluate().
    rows+=corroborated(data.get('live',[]),data.get('world',[])+data.get('business',[]),now,window=horizon)
    for row in rows:
        try:
            t=stamp(row['at'])
            if not fresh(t,now,horizon) or not news_ok(row): continue
            key=str(row['id'])
            history[key]=dict(at=t,kind=row['kind'],headline=row['headline'][:180],
                              sources=row['sources'][:2])
        except (KeyError,ValueError,TypeError): continue
    # Bounded storage; preserve the most recent 120 verified items.
    if len(history)>120:
        state['macro_headlines']=dict(sorted(history.items(),key=lambda p:p[1]['at'],reverse=True)[:120])

def overnight_news(state,cutoff,now):
    return sorted((row for row in state.get('macro_headlines',{}).values()
                   if cutoff<row['at']<=now),key=lambda row:row['at'],reverse=True)

def briefing_card(card,details,previous,slot_label,*,asia_expected=None,headlines=()):
    """Use the identical seven-factor scorecard, then add compact gold context."""
    prices=details['prices']
    f=details['factors']
    is_asia=asia_expected is not None
    def quote_text(symbol,label):
        q=prices.get(symbol)
        if not q: return label+' unavailable'
        if symbol=='^TNX':
            bps=(D(q['price'])-D(q['previous']))*100
            return f'{label} {D(q["price"]):.3f}% ({bps:+.1f} bp)'
        return f'{label} {D(q["price"]):.2f} ({D(q["day_change"]):+.2f}%)'
    def effect(v):
        return {1:'supports gold',-1:'pressures gold',0:'neutral for gold',None:'unscored'}[v]
    fv=details['fed_votes']
    fed_text=(f'{len(fv)} scored Fed/data/auction signal(s), {effect(f[2])}' if fv
              else 'No new scored Fed/data/auction event in 60 min; neutral by rule')
    oil_text=(('oil/yields override '+effect(f[4])) if details['oil_synced']
              else 'oil/yields not synchronized; neutral by rule')
    holdings=details.get('holdings')
    flow=(f'GLD {D(holdings[1]):+.2f} t ({holdings[0]})' if holdings else 'GLD tonnage unavailable')
    if is_asia and holdings and len(holdings)>=3:
        flow+=f'; total {D(holdings[2]):.2f} t'
    cb=details.get('central_banks')
    bank=(f'CB {D(cb):+.2f} t; {effect(f[6])}' if cb is not None else 'CB neutral: no fresh reserve input')
    explanation=[f'**{slot_label}**','**Gold fundamentals**',
        f'- {quote_text("^TNX","10Y")} — {effect(f[0])}; {quote_text("DX-Y.NYB","DXY")} — {effect(f[1])}. Yields affect gold\'s opportunity cost; USD moves affect dollar-priced gold.',
        f'- {fed_text}. Fed repricing can change the direction of yields and USD.',
        f'- {quote_text("^VIX","VIX")} — {effect(f[3])}; {quote_text("CL=F","WTI")} — {oil_text}. Oil inflation is not automatically bullish for gold.',
        f'- {flow} — {effect(f[5])}; {bank}. Physical and institutional demand is a slower driver.']
    explanation.append('**Overnight changes since Post-NY wrap**' if is_asia else '**Changes since previous ntfy briefing**')
    if previous and len(previous.get('factors',[]))==7:
        arrow={-1:'Bearish',0:'Neutral',1:'Bullish',None:'Missing'}
        prev_f=previous['factors']
        shifts=[f'{name}: {arrow[old]} → {arrow[new]}' for name,old,new in zip(BRIEFING_FACTOR_NAMES,prev_f,f) if old!=new]
        reference=('Scheduled '+asia_expected.strftime('%d %b %H:%M IST')+'; actual snapshot '+clock(previous['at'])) if is_asia else clock(previous['at'])
        explanation.append(reference+' — '+('; '.join(shifts) if shifts else 'All seven votes unchanged.'))
        old_total,new_total=weighted(prev_f)[3],weighted(f)[3]
        if old_total is not None and new_total is not None:
            explanation.append(f'Weighted score {float(old_total):+.3f} → {float(new_total):+.3f}; change {float(new_total-old_total):+.3f}.')
        previous_prices=previous.get('prices',{})
        moves=[]
        for symbol,label in [('^TNX','10Y'),('DX-Y.NYB','DXY'),('^VIX','VIX'),('CL=F','WTI')]:
            a,b=previous_prices.get(symbol),prices.get(symbol)
            if not a or not b:
                if is_asia: moves.append(label+' comparison unavailable')
                continue
            if b['at']<=a['at']:
                if is_asia: moves.append(label+' no newer quote ('+clock(b['at'])+')')
                continue
            prior,latest=D(a['price']),D(b['price'])
            if prior<=0: continue
            span=f' {prior:.3f}→{latest:.3f}' if is_asia and symbol=='^TNX' else f' {prior:.2f}→{latest:.2f}' if is_asia else ''
            if symbol=='^TNX': moves.append(f'{label}{span} ({(latest-prior)*100:+.1f} bp)' if is_asia else f'{label} {(latest-prior)*100:+.1f} bp')
            else: moves.append(f'{label}{span} ({(latest/prior-1)*100:+.2f}%)' if is_asia else f'{label} {(latest/prior-1)*100:+.2f}%')
        if moves: explanation.append('Newer quotes vs prior snapshot: '+', '.join(moves)+'.')
        else: explanation.append('No newer comparable market quotes.')
        if is_asia:
            old_holdings=previous.get('holdings')
            if not old_holdings or not holdings:
                explanation.append('GLD: dated physical holdings comparison unavailable.')
            elif holdings[0]<=old_holdings[0]:
                explanation.append('GLD: no newer tonnage observation ('+holdings[0]+'); daily flow is not a new overnight change.')
            elif len(old_holdings)>=3 and len(holdings)>=3:
                old_t,new_t=D(old_holdings[2]),D(holdings[2])
                explanation.append(f'GLD physical tonnes: {old_t:.2f} ({old_holdings[0]}) → {new_t:.2f} ({holdings[0]}), {new_t-old_t:+.2f} t.')
            else:
                explanation.append(f'GLD daily flow: {D(old_holdings[1]):+.2f} t ({old_holdings[0]}) → {D(holdings[1]):+.2f} t ({holdings[0]}); exact holdings difference unavailable.')
    else:
        if is_asia: explanation.append('No saved Post-NY wrap for '+asia_expected.strftime('%d %b %H:%M IST')+'; cannot calculate actual overnight differences. Current readings/score use the existing prior-close baseline.')
        else: explanation.append('No previous ntfy briefing saved; this starts the comparison baseline.')
    links=[]
    if is_asia:
        explanation.append('**Overnight verified Fed / OPEC+ / war news**')
        if not headlines:
            explanation.append('No qualifying verified new headline found in the monitored feeds; coverage can be incomplete.')
        else:
            for news in headlines[:3]:
                channel={'fed':'Watch yield/USD repricing for gold.', 'opec+':'Oil may affect inflation and yields; apply override.',
                         'war':'Watch safe-haven demand versus oil/yields.'}[news['kind']]
                explanation.append(f'- {clock(news["at"])} {news["kind"].upper()}: {news["headline"]} — {channel}')
                links.extend(news['sources'][:1])
            if len(headlines)>3: explanation.append(f'{len(headlines)-3} more verified items; showing the three most recent.')
    msg=breaking_card(card,explanation,links)
    # ntfy.sh's payload cap is 4096 bytes. Preserve the seven-factor table/footer.
    if len(msg.encode('utf8'))>4000:
        if is_asia:
            # Keep the overnight comparison and newest headline even if long
            # headlines exceed the service cap. The scorecard remains intact.
            compare_at=explanation.index('**Overnight changes since Post-NY wrap**')
            news_at=explanation.index('**Overnight verified Fed / OPEC+ / war news**')
            msg=breaking_card(card,explanation[:2]+explanation[compare_at:news_at+2],links[:1])
        else: msg=breaking_card(card,explanation[:6]+['Comparison available next briefing; condensed for delivery.'],[])
    return msg

def test_snapshot():
    # Re-read all feeds. Changes to alert marks and pending messages stay in memory.
    state=json.loads(STATE.read_text(encoding='utf8')) if STATE.exists() else {}
    data=readfeeds(state,time.time(),True)
    details={}
    _,message=evaluate(state,data,time.time(),snapshot=True,details=details)
    message=briefing_card(message,details,state.get('last_briefing'),'TEST — Scheduled briefing preview')
    print(message,flush=True)
    push(message,test=True)
    print('ntfy confirmed priority 5 (max). Check the locked phone for delivery and sound.')

def push(message,*,test=False,briefing=None):
    # Only ChatGPT delivers scheduled reports. Keep breaking events independent.
    if briefing is not None:
        log('Scheduled ntfy suppressed; local snapshot only',briefing)
        return
    return _transport(message,test=test,briefing=briefing)

def _transport(message,*,test=False,briefing=None):
    title=('SONAR TEST | Gold fundamentals' if test else
           'SONAR | '+briefing if briefing else 'SONAR BREAKING | Gold fundamentals')
    headers={'Title':title,'Priority':'max','Markdown':'yes',
             'Content-Type':'text/plain; charset=utf-8','User-Agent':'SONAR/2.2'}
    if opt('NTFY_TOKEN'): headers['Authorization']='Bearer '+opt('NTFY_TOKEN')
    req=Request('https://ntfy.sh/'+topic(),data=message.encode('utf-8'),headers=headers,method='POST')
    with build_opener(NoRedirect).open(req,timeout=15) as response:
        reply=json.loads(response.read(65536))
    if not reply.get('id'): raise FeedError('ntfy did not return a message ID')
    if reply.get('priority')!=5:
        # An accepted live message should not be repeatedly delivered.
        warning='ntfy accepted the message but did not confirm maximum priority'
        if test: raise FeedError(warning)
        log(warning)
    else:
        log('ntfy confirmed priority 5 (max)')

def cycle(check=False):
    state=json.loads(STATE.read_text(encoding='utf8')) if STATE.exists() else {}
    now=time.time()
    if not check and not weekday(now):
        log('Weekend IST. No scan or notification.')
        return
    data=readfeeds(state,now,check)
    now=time.time()
    window=briefing_slot(now)
    if window or check:
        gaps=scan_gaps(state,data,now)
        if window:
            state['scan_slot']=window[0]
            state['scan_gaps']=gaps
        log('Cloud feed subset only | missing, empty or dated:', ', '.join(gaps) or 'none',
            '| silent recheck on next batch scan' if gaps and window else '')
    if window and not check:
        try:
            v2_audit(state,data,now,window)
        except (ValueError,TypeError,KeyError,AttributeError,OverflowError,ArithmeticError):
            log('V2 input error: STAND ASIDE')
        save(STATE,state)
    details={}
    events,summary=evaluate(state,data,now,check,snapshot=not check,details=details)
    if check:
        log(len(events),'potential events. No push.'); return
    if not weekday(now): return
    migrate_briefings(state)
    remember_macro_news(state,data,now)
    failed=not any(k in data for k in (*SYMS,'fed','auctions','live','world','business'))
    pending=state.setdefault('pending',{})
    for key,t,text,url in events:
        pending.setdefault(key,[t,text,url,summary])
    for key in list(pending):
        if not fresh(pending[key][0],now,900):
            log('Expired unsent alert',key); del pending[key]
        elif '| Factor | Gold | Score |' not in pending[key][3]:
            # A pre-upgrade queue entry only has a compact legacy summary.
            pending[key][3]='Updated snapshot\n\n'+summary
    save(STATE,state)
    if not pending and not failed: log('Scan complete. No new qualifying events.')
    while pending and weekday(time.time()):
        card=next(iter(pending.values()))[3]
        keys=[key for key,item in pending.items() if item[3]==card][:3]
        lines=[clock(pending[k][0])+' • '+pending[k][1][:200] for k in keys]
        links=list(dict.fromkeys(url for k in keys for url in pending[k][2].splitlines()))
        msg=breaking_card(card,lines,links)
        push(msg)
        for k in keys:
            state['seen'][k]=now
            del pending[k]
        save(STATE,state)
        log('ntfy accepted',len(keys),'events')
    due=briefing_slot(now)
    if due and due[0]>(state.get(due[2]) or {}).get('slot',''):
        slot,label,key=due
        if key=='post_asia':
            previous,expected=post_asia_baseline(state,now)
            cutoff=previous['at'] if previous else expected.timestamp()
            message=briefing_card(summary,details,previous,label,asia_expected=expected,
                                  headlines=overnight_news(state,cutoff,now))
        else:
            # Post-Asia must not replace the evening sequence's baseline.
            previous=state.get('last_briefing') or {}
            message=briefing_card(summary,details,previous,label)
        push(message,briefing=label)
        state[key]={**details,'slot':slot}
        if key!='post_asia': state['last_briefing']=state[key].copy()
        save(STATE,state)
        log('Scheduled baseline stored locally',label,slot)
    if failed: raise FeedError('All primary scan feeds failed. Check feed errors above.')

def run_once():
    """One pass only. A nonzero exit lets the scheduler report failed checks."""
    log('SONAR single scan | weekdays IST')
    try:
        cycle()
    except Exception as exc:
        log('Single scan failed',reason(exc))
        return 1
    return 0
def tests():
    from unittest.mock import patch
    with patch(__name__+'.log'): v2_tests()
    assert oil(D('1.5'),1) is None and oil(D('1.50001'),1)==-1
    assert oil(D('0.0001'),-1)==1 and oil(2,0) is None
    assert [auction_score(x) for x in (None,-1,0,1.5,1.501)]==[None,1,0,0,-1]
    assert edge('^VIX',10)==0 and edge('^VIX',10.01)==1 and edge('^VIX',-11)==0
    assert [edge('CL=F',x) for x in (-2.51,-2.5,2.5,2.51)]==[-1,0,0,1]
    assert verdict([1]*7)=='BULLISH +1.000'
    assert verdict([-1]*7)=='BEARISH -1.000'
    assert verdict([1,0,-1,1,0,-1,0])=='BULLISH +0.050'
    for s in (1,-1):
        assert verdict([s]*3+[-s]*2+[None,None]).startswith('MIXED')
    assert verdict([0]*6+[None]).startswith('INCOMPLETE')
    at='2026-12-24T18:00:00Z'
    now=stamp(at)
    quiet={'cache':{'holdings':[now,['2026-12-24','0']]},'votes':{'expired':[now-3601,1]}}
    quotes={k:dict(at=at,price=100,previous=100) for k in ('^TNX','DX-Y.NYB','^VIX')}
    result=evaluate(quiet,quotes,now)[1]
    assert result.startswith('NEUTRAL +0.000') and all(v in result for v in ('Fed0','Oil0','CB0'))
    quotes['CL=F']=dict(at=at,price=102,previous=100,contract='CL=F',baseline_contract='CL=F')
    quotes['^TNX'].update(at='2026-12-23T18:00:00Z',price=101)
    assert 'Oil BEARISH' in evaluate(quiet,quotes,now)[1]
    quotes['^TNX']['price']=99
    assert 'Oil STRONGLY BULLISH' in evaluate(quiet,quotes,now)[1]
    quotes['^TNX']['at']='2026-12-23T17:59:59Z'
    result=evaluate(quiet,quotes,now)[1]
    assert 'Oil0' in result and 'INCOMPLETE' not in result
    quotes['bridge']={'central_banks':dict(at=at,net_tonnes=10)}
    quiet['votes']['current']=[now,1]
    result=evaluate(quiet,quotes,now)[1]
    assert 'Fed+' in result and 'CB+' in result
    assert weekday(now) and not weekday(now+2*86400)
    q=dict(price=111,previous=100,at=at)
    assert change(q,now+181)==11 and change(q,now+12*3600)==11
    assert change(q,now+37*3600) is None
    assert not evaluate({}, {'^VIX':q},now+181)[0]
    assert 'Delayed context' in evaluate({}, {'^VIX':q},now+181)[1]
    assert surprise(dict(name='Core CPI',actual='2.1%',forecast='2%'))==-1
    assert surprise(dict(name='Unemployment Rate',actual='4.2%',forecast='4%'))==1
    assert surprise(dict(name='Non Farm Payrolls',actual='150K',forecast='0.2M'))==1
    news=dict(id='1',at=at,kind='war',breaking=True,verified=True,headline='Verified event',
              sources=['https://a.example/','https://b.example/'])
    assert news_ok(news) and not news_ok(dict(news,headline='Opinion about war'))
    assert not news_ok(dict(news,verified=False))
    state={}
    data={'^VIX':q,'bridge':{'news':[news],'wi':{'T':dict(at='2026-12-24T17:59:50Z',yield_pct='4.200')},
          'auctions':[dict(at=at,term=10,cusip='T',high_pct='4.216',btc=2,source='https://example.org/')]}}
    events,summary=evaluate(state,data,now)
    assert len(events)==3 and 'Fed−' in summary and '1.600 bp' in events[1][2]
    state['seen'].update({e[0]:now for e in events})
    assert not evaluate(state,data,now+60)[0]
    q['price']=100
    assert not evaluate(state,data,now+90)[0]
    q.update(price=112,at='2026-12-24T18:02:00Z')
    assert len(evaluate(state,data,now+120)[0])==1
    import tempfile
    from unittest.mock import patch
    with patch(__name__+'._transport') as network, patch(__name__+'.log'):
        for _,_,label,_ in BRIEFING_SLOTS:
            push('must stay local',briefing=label)
        network.assert_not_called()
    assert {'FF','real','holdings','^TNX'} <= set(scan_gaps({},{},time.time()))
    assert '^TNX' in scan_gaps({}, {'^TNX':dict(price=4,previous=4,at=time.time()-86401)},time.time())
    # Manual snapshot during a quiet weekend must send once, without touching disk.
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder)/'state.json'
        tmp.write_text(json.dumps({'cache':{'holdings':[now,['2026-12-24','0']]}}),encoding='utf8')
        before=tmp.read_bytes()
        flat={k:dict(at='2026-12-26T10:00:00Z',price=100,previous=100) for k in ('^TNX','DX-Y.NYB','^VIX')}
        with patch.dict(os.environ,{'NTFY_TOPIC':'sonar-gold-test'}), patch(__name__+'.STATE',tmp), \
             patch(__name__+'.readfeeds',return_value=flat), patch(__name__+'.build_opener') as opener, \
             patch('builtins.print'), patch.object(time,'time',return_value=stamp('2026-12-26T10:00:00Z')):
            send=opener.return_value.open
            send.return_value.__enter__.return_value.read.return_value=b'{"id":"simulated","priority":5}'
            test_snapshot()
            request=send.call_args.args[0]
            body=request.data.decode('utf8')
            assert send.call_count==1 and request.get_header('Priority')=='max'
            assert request.full_url=='https://ntfy.sh/sonar-gold-test' and tmp.read_bytes()==before
            assert request.get_header('Markdown')=='yes'
            assert 'NEUTRAL +0.000' in body and body.count('| ⚪ Neutral | 0 |')==7
            assert '░'*10 in body and body.count('Trading Takeaway')==1
    bearish=scorecard([-1]*7,now,[],{'^TNX':now-600,'CL=F':now-600},None)
    assert '🔴 BEARISH -1.000' in bearish and '█'*10 in bearish
    assert bearish.count('| 🔴 Bearish | -1 |')==7
    sample_msg=breaking_card(bearish,['Event'],['https://example.org','https://example.org/'+'a'*4000])
    assert sample_msg.splitlines()[-1].startswith('Delayed: 10Y/WTI ')
    assert 'https://example.org' in sample_msg and len(sample_msg.encode())<=4000
    assert 'overridden' in scorecard([1,1,1,-1,-1,1,1],now,[],{},None)
    assert 'Missing data' in scorecard([None,0,0,0,0,0,0],now,[],{},None)
    with tempfile.TemporaryDirectory() as folder:
        target=Path(folder)/'state.json'
        with patch.dict(globals(),{'STATE':target,'readfeeds':lambda *args:{'^VIX':q}}), patch.object(time,'time',return_value=now+120), patch(__name__+'.briefing_slot',return_value=None):
            with patch(__name__+'.push',side_effect=ConnectionError):
                try: cycle()
                except ConnectionError: pass
            backlog=json.loads(target.read_text(encoding='utf8'))['pending']
            assert len(backlog)==1
            saved_card=next(iter(backlog.values()))[3]
            q['price']=100
            with patch(__name__+'.push') as send, patch(__name__+'.log'):
                cycle()
                cycle()
                assert send.call_count==1 and '^VIX' in send.call_args.args[0]
                assert send.call_args.args[0].startswith(saved_card) and '| VIX | 🟢 Bullish | +1 |' in saved_card
            assert not json.loads(target.read_text(encoding='utf8'))['pending']
    sample=[dict(country='USD',title='Core PCE Price Index m/m',date=at,forecast='0.3%')]
    assert not result_rows(sample,[],now)
    line=('US core PCE +0.2% vs +0.3% expected',now,'https://investinglive.com/news/test')
    assert surprise(result_rows(sample,[line],now)[0])==1
    assert not result_rows(sample,[('US core PCE preview +0.2% vs +0.3% expected',now,line[2])],now)
    with patch(__name__+'.fetch',return_value=json.dumps(sample)):
        assert ff()==sample
    with patch(__name__+'.fetch',side_effect=[ValueError(),'<weeklyevents><event><country>USD</country><date>12-24-2026</date><time>8:30am</time><title>CPI m/m</title></event></weeklyevents>']):
        assert stamp(ff()[0]['date'])==stamp('2026-12-24T13:30:00Z')
    assert not corroborated([line],[],now)
    with tempfile.TemporaryDirectory() as folder:
        target=Path(folder)/'state.json'
        save(target,{'cache':{'holdings':[now,['2026-12-24','1']]}})
        simulated={k:dict(price=99,previous=100,at=at) for k in ('^TNX','DX-Y.NYB')}
        simulated['^VIX']=dict(price=112,previous=100,at=at)
        with patch.dict(os.environ,{'NTFY_TOPIC':'sonar-gold-test'}), patch(__name__+'.STATE',target), \
             patch(__name__+'.readfeeds',return_value=simulated), patch(__name__+'.build_opener') as opener, \
             patch(__name__+'.log'), patch.object(time,'time',return_value=now), patch(__name__+'.briefing_slot',return_value=None):
            post=opener.return_value.open
            post.return_value.__enter__.return_value.read.return_value=b'{"id":"simulated","priority":5}'
            cycle()
            cycle()
            req=post.call_args.args[0]
            message=req.data.decode('utf8')
            assert post.call_count==1 and req.get_header('Priority')=='max'
            assert 'BREAKING' in req.get_header('Title') and 'TEST' not in req.get_header('Title')
            assert req.get_header('Markdown')=='yes' and '██████░░░░' in message
            assert message.startswith('**🟢 BULLISH +0.583') and 'Lower yields may support gold.' in message
            assert all('| '+name+' | 🟢 Bullish | +1 |' in message for name in ('US 10Y','DXY','VIX','GLD'))
            assert all('| '+name+' | ⚪ Neutral | 0 |' in message for name in ('Fed/data','Oil','Central banks'))
            assert '^VIX' in message and 'https://' in message and message.count('Trading Takeaway')==1
    # Scheduled reports are independent of event triggers; retry failed sends,
    # suppress duplicate successful reports, and compare consecutive snapshots.
    pre=stamp('2026-12-24T18:02:00+05:30')
    post_time=stamp('2026-12-24T22:47:00+05:30')
    assert briefing_slot(pre)[1]=='Pre-NY Session Briefing'
    assert briefing_slot(post_time)[1]=='Post-NY Session Wrap'
    assert briefing_slot(pre-180) is None and briefing_slot(pre+91*60) is None
    assert briefing_slot(pre+2*86400) is None
    asia=stamp('2026-12-25T14:32:00+05:30')
    assert briefing_slot(asia)[2]=='post_asia'
    assert briefing_slot(asia-120)[2]=='post_asia'
    assert briefing_slot(asia-121) is None
    assert briefing_slot(asia+88*60)[2]=='post_asia'
    assert briefing_slot(asia+88*60+1) is None
    assert expected_post_ny(stamp('2026-12-28T14:30:00+05:30')).isoformat(timespec='minutes')=='2026-12-25T22:45+05:30'
    with tempfile.TemporaryDirectory() as folder:
        target=Path(folder)/'state.json'
        save(target,{'cache':{'holdings':[pre,['2026-12-24','1']]}})
        def briefing_quotes(at_time,dxy):
            when=DT.fromtimestamp(at_time,IST).isoformat()
            return {'^TNX':dict(price=4.1,previous=4.2,at=when),
                    'DX-Y.NYB':dict(price=dxy,previous=100,at=when),
                    '^VIX':dict(price=100,previous=100,at=when)}
        with patch.dict(os.environ,{'NTFY_TOPIC':'sonar-gold-test'}), patch(__name__+'.STATE',target), \
             patch(__name__+'.readfeeds',return_value=briefing_quotes(pre,99)) as feeds, \
             patch(__name__+'.build_opener') as opener, patch(__name__+'.log'), \
             patch(__name__+'.push',_transport), patch.object(time,'time',return_value=pre) as fake_time:
            post=opener.return_value.open
            post.return_value.__enter__.return_value.read.return_value=b'{"id":"simulated","priority":5}'
            post.side_effect=ConnectionError
            try: cycle()
            except ConnectionError: pass
            else: raise AssertionError('scheduled delivery failure did not propagate')
            assert 'last_briefing' not in json.loads(target.read_text(encoding='utf8'))
            post.side_effect=None
            cycle()
            first=post.call_args.args[0]
            assert 'Pre-NY Session Briefing' in first.get_header('Title')
            assert first.get_header('Priority')=='max' and first.get_header('Markdown')=='yes'
            assert 'No previous ntfy briefing saved' in first.data.decode('utf8')
            cycle()
            assert post.call_count==2
            fake_time.return_value=post_time
            feeds.return_value=briefing_quotes(post_time,101)
            cycle()
            second=post.call_args.args[0]
            body=second.data.decode('utf8')
            assert post.call_count==3 and 'Post-NY Session Wrap' in second.get_header('Title')
            assert 'DXY: Bullish → Bearish' in body and 'Weighted score' in body
            assert 'Trading Takeaway' in body and '| Central banks |' in body
            assert body.count('Trading Takeaway')==1 and len(second.data)<=4000
            cycle()
            assert post.call_count==3
            # Prior wrap is the only valid baseline. A misleading, more recent
            # pre-NY or prior Post-Asia snapshot must not replace it.
            saved=json.loads(target.read_text(encoding='utf8'))
            assert saved['pre_ny']['slot'].endswith('18:00+05:30')
            assert saved['post_ny']['slot'].endswith('22:45+05:30')
            evening_baseline=saved['last_briefing'].copy()
            saved['post_ny']['holdings']=['2026-12-24','1','1000.00']
            saved['cache']['holdings']=[asia,['2026-12-25','2.5','1002.50']]
            save(target,saved)
            fake_time.return_value=asia
            overnight=dict(id='overnight',at=DT.fromtimestamp(asia-7200,IST).isoformat(),kind='opec+',breaking=True,verified=True,
                           headline='OPEC+ confirms output cut',sources=['https://a.example/news','https://b.example/news'])
            asia_quotes=briefing_quotes(asia,99)
            asia_quotes['fed']=[overnight]
            feeds.return_value=asia_quotes
            cycle()
            req=post.call_args.args[0]
            body=req.data.decode('utf8')
            assert post.call_count==4 and 'Post-Asia / Early London Briefing' in req.get_header('Title')
            assert req.get_header('Priority')=='max' and req.get_header('Markdown')=='yes'
            assert 'Overnight changes since Post-NY wrap' in body and '24 Dec 22:45 IST' in body
            assert 'DXY: Bearish → Bullish' in body and 'GLD physical tonnes:' in body and '+2.50 t' in body
            assert 'OPEC+ confirms output cut' in body and 'https://a.example/news' in body
            assert len(req.data)<=4000 and '| Central banks |' in body
            saved=json.loads(target.read_text(encoding='utf8'))
            assert saved['post_asia']['slot']=='2026-12-25T14:30+05:30'
            assert saved['last_briefing']==evening_baseline and saved['post_ny']['slot'].endswith('22:45+05:30')
            cycle()
            assert post.call_count==4
            # Keep the 6 PM baseline on Post-NY (not the intervening 2:30 report).
            fake_time.return_value=asia+210*60
            feeds.return_value=briefing_quotes(asia+210*60,101)
            cycle()
            assert post.call_count==5 and 'Pre-NY Session Briefing' in post.call_args.args[0].get_header('Title')
            assert 'All seven votes unchanged.' in post.call_args.args[0].data.decode('utf8')
            legacy={'last_briefing':evening_baseline}
            migrate_briefings(legacy)
            assert post_asia_baseline(legacy,asia)[0]==evening_baseline
            assert post_asia_baseline({'pre_ny':evening_baseline},asia)[0] is None
    from zipfile import ZipFile
    buf=io.BytesIO()
    with ZipFile(buf,'w') as archive:
        archive.writestr('xl/sharedStrings.xml','<sst><si><t>Total Net Asset Value Tonnes in the Trust</t></si></sst>')
        archive.writestr('xl/worksheets/sheet1.xml','''<worksheet><sheetData>
        <row><c r="A1" t="inlineStr"><is><t>Date</t></is></c><c r="D1" t="s"><v>0</v></c></row>
        <row><c r="A2"><v>45001</v></c><c r="D2"><v>1001.2</v></c></row>
        <row><c r="A3"><v>45000</v></c><c r="D3"><v>1000.1</v></c></row>
        </sheetData></worksheet>''')
    assert parse_holdings(buf.getvalue())==['2023-03-16','1.1','1001.2']
    assert parse_holdings(b'Date,Gold tonnes\n2026-12-01,"1,001.2"\n2026-12-02,999.1\n')[1]=='-2.1'
    assert fred_csv('observation_date,DFII10\n2026-12-01,1.2\n2026-12-02,.\n2026-12-03,1.4')[1]=='0.2'
    xml='<feed>'+''.join(f'<properties><NEW_DATE>2026-12-0{i}</NEW_DATE><TC_10YEAR>{i}.1</TC_10YEAR></properties>' for i in (1,2))+'</feed>'
    with patch(__name__+'.fetch',side_effect=[TimeoutError(),xml]), patch(__name__+'.log'):
        assert daily(FRED)[:2]==['2026-12-02','1.0']
    day=DT(2026,12,24).date()
    row=dict(CompetitiveAuctionCloseDate=str(day)+'T00:00:00',CompetitiveAuctionCloseTime='01:00 PM',
             Cusip='TEST10',SecurityType='Note',OriginalSecurityTerm='10-Year',HighYield='4.2',BidToCoverRatio='2.3')
    assert parse_auctions('[]',day)==[]
    assert parse_auctions(json.dumps([dict(row,InflationProtected='Yes')]),day)==[]
    assert parse_auctions(json.dumps({'data':[row]}),day)[0]['at']=='2026-12-24T13:00:00-05:00'
    table='<table><tr>'+''.join('<th>'+k+'</th>' for k in row)+'</tr><tr>'+''.join('<td>'+v+'</td>' for v in row.values())+'</tr></table>'
    with patch(__name__+'.fetch',side_effect=['not json',table]):
        assert auctions(now)[0]['btc']=='2.3'
    with patch(__name__+'.cycle') as scan, patch(__name__+'.log'), patch.object(time,'sleep') as sleep:
        assert run_once()==0
        scan.assert_called_once_with()
        sleep.assert_not_called()
        scan.side_effect=ConnectionError
        assert run_once()==1 and scan.call_count==2
    print('Offline checks passed. No network calls.')
def main():
    if hasattr(sys.stdout,'reconfigure'): sys.stdout.reconfigure(errors='replace')
    parser=argparse.ArgumentParser(description='SONAR • weekday IST macro alerts')
    group=parser.add_mutually_exclusive_group()
    for arg in ['setup','test','check','self-test']: group.add_argument('--'+arg,action='store_true')
    group.add_argument('--once',action='store_true',help='Run one weekday IST scan, send qualifying breaking alerts only, then exit')
    parser.add_argument('--topic',help='Override ntfy topic for this run only')
    args=parser.parse_args()
    if args.topic: os.environ['NTFY_TOPIC']=args.topic
    if args.self_test: return tests()
    if args.setup:
        if not opt('NTFY_TOPIC'):
            C['NTFY_TOPIC']='sonar-'+secrets.token_hex(20)
            save(CFG,C)
        print('Subscribe in ntfy on ntfy.sh. Keep this topic secret:',topic())
        return
    try: import yfinance
    except ImportError: raise SystemExit('Install with python -m pip install yfinance tzdata')
    if args.check: return cycle(True)
    topic()
    if args.test:
        try: return test_snapshot()
        except Exception as e: raise SystemExit('Test failed: '+reason(e)) from None
    if args.once: raise SystemExit(run_once())
    log('SONAR running • weekdays IST • 60 s • Ctrl+C to stop')
    log('No API keys. Best-effort feeds. Check --check for coverage.')
    while True:
        start=time.monotonic()
        try: cycle()
        except Exception as e:
            log('Cycle error',type(e).__name__,getattr(e,'code',''))
        time.sleep(max(1,60-(time.monotonic()-start)))
if __name__=='__main__':
    try: main()
    except KeyboardInterrupt: pass
