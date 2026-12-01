import*as f from'node:fs';
const e=process.env,I=e.MAKEFUN_INPUT_DIR??'/input',U=e.MAKEFUN_OUTPUT_DIR??'/output';
const er=c=>({e:c}),ie=v=>v&&typeof v==='object'&&'e'in v;
const[DIV,VAL,REF,NAM,NA,NUM,CIR]='#DIV/0! #VALUE! #REF! #NAME? #N/A #NUM! #CIRC!'.split(' ').map(er);
const fi=x=>Number.isFinite(x)?x:NUM,w=v=>ie(v)?v:Math.trunc(v);
const NR=/^([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)(%?)$/;
const N=v=>typeof v==='string'?(m=>m?Number(m[1])/(m[2]?100:1):VAL)(NR.exec(v.trim())):typeof v==='number'?v:v===null?0:ie(v)?v:v?1:0;
const T=v=>typeof v==='string'?v:v===null?'':ie(v)?v:v===true?'TRUE':v===false?'FALSE':v===0?'0':''+ +v.toPrecision(15);
const B=v=>typeof v!=='string'?(typeof v==='boolean'||ie(v)?v:v===null?false:v!==0):/^TRUE$/i.test(v)?true:/^FALSE$/i.test(v)?false:VAL;
const K=v=>typeof v==='number'?0:typeof v==='string'?1:2;
const O=(a,b)=>{const x=K(a),y=K(b);if(x!==y)return x<y?-1:1;if(x===1)a=a.toLowerCase(),b=b.toLowerCase();return a<b?-1:a>b?1:0;};
const L=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||ie(x)||K(x)!==K(v))continue;const o=O(x,v);if(t===0){if(!o)return k;}else if(t===1?o<=0:o>=0)f=k;else break;}return f;};
const S=(y,m,d)=>Date.UTC(y,m-1,d)/864e5+25569;
const D=n=>new Date((n-25569)*864e5).toISOString().split(/[-T]/).map(Number);
const TR=/\s*(?:(\d+\.?\d*)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const tk=s=>{const o=[];let a=0;while(a<s.length){TR.lastIndex=a;const m=TR.exec(s);if(!m)break;a=TR.lastIndex;o.push(m[1]?[0,+m[1]]:m[2]?[0,m[2].slice(1,-1).replaceAll('""','"')]:m[3]?[1,m[3].replaceAll('$','')]:m[4]?[2,m[4].toUpperCase()]:[3,m[5]]);}return o;};
const rc=s=>[s.charCodeAt(0)-64,+s.slice(1)];
let RF;
const pa=s=>{const ts=tk(s);let i=0;RF=[];
const is=v=>ts[i]&&ts[i][0]===3&&ts[i][1]===v;
const LV=['=<><><=>=','&','+-','*/','^'];
const P=d=>{const q=()=>d>3?pc():P(d+1);let a=q();while(ts[i]&&ts[i][0]===3&&LV[d].includes(ts[i][1])){const o=ts[i++][1];a=[7,o,a,q()];}return a;};
const prim=()=>{const t=ts[i++];if(!t)throw 0;
if(t[0]===0)return[0,t[1]];
if(t[0]===1){const p=t[1].split(':');const a=rc(p[0]),b=rc(p[1]||p[0]);const r=[p[1]?9:2,Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])];RF.push(r);return r;}
if(t[0]===2){if(is('(')){i++;const g=[];if(!is(')'))do{g.push(P(0));}while(is(',')&&i++);if(!is(')'))throw 0;i++;return[4,t[1],g];}const w=t[1];if(w==='TRUE'||w==='FALSE')return[0,w==='TRUE'];return[3,w];}
if(t[1]==='('){const e=P(0);if(!is(')'))throw 0;i++;return e;}
throw 0;};
const un=()=>is('-')||is('+')?[5,ts[i++][1],un()]:prim();
const pc=()=>{let a=un();while(is('%')){i++;a=[6,a];}return a;};
const t=P(0);if(ts[i])throw 0;return t;};
const co=c=>c[0]==="'"?c.slice(1):c==='TRUE'?true:c==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(c)?+c:c;
const fm=v=>ie(v)?v.e:typeof v==='string'?JSON.stringify(v):v===null?'0':v===true?'TRUE':v===false?'FALSE':''+v;
const ac=(a,l,h)=>a.length>=l&&a.length<=h;
const sm=x=>x.reduce((a,b)=>a+b,0);
const sv=text=>{
  const at=[];
  for(const l of text.split('\n')){const t=l.indexOf('\t');if(t<1)continue;const n=l.slice(t+1),f=n[0]==='=';let a=null,g=null;if(f){a=pa(n.slice(1));g=RF;}const r=+l.slice(1,t),c=l.charCodeAt(0)&31;at[r*32+c]={ref:l.slice(0,t),c,r,f,a,g,v:f?undefined:co(n)};}
  const fs=at.filter(x=>x&&x.f);
  for(const f of fs)f.d=f.g.flatMap(r=>fs.filter(g=>g.c>=r[1]&&g.c<=r[3]&&g.r>=r[2]&&g.r<=r[4]));
  const cg=new Set();
  for(const f of fs){f._=f;const q=[f];W:while(q.length){const v=q.pop();for(const w of v.d){if(w===f){cg.add(f);break W;}if(w._!==f)q.push(w),w._=f;}}}
  const cv=(c,r)=>{const x=at[r*32+c];if(!x||!x.f)return x?x.v:null;if(cg.has(x))return CIR;return x.v===undefined?x.v=ev(x.a)??0:x.v;};
  const rt=n=>n[0]===2||n[0]===9?n:null;
  const cs=q=>{const o=[];for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(cv(c,r));return o;};
  const ns=a=>{const o=[];for(const x of a){const q=rt(x);for(const v of q?cs(q):[N(ev(x))]){if(ie(v))return v;typeof v==='number'&&o.push(v);}}return o;};
  const ag=(a,f)=>{const x=ns(a);return ie(x)?x:f(x);};
  const wn=a=>w(N(ev(a)));
  const sd=(a,l)=>{if(!ac(a,1,2))return VAL;const t=T(ev(a[0]));if(ie(t))return t;const n=a.length===2?wn(a[1]):1;if(ie(n))return n;if(n<0)return VAL;return l?t.slice(0,n):n===0?'':t.slice(-n);};
  const pt=(a,k)=>{if(!ac(a,1,1))return VAL;const x=N(ev(a[0]));if(ie(x))return x;const n=Math.floor(x);return n<61||n>2958465?NUM:D(n)[k];};
  const G={
    SUM:a=>ag(a,x=>fi(sm(x))),
    AVERAGE:a=>ag(a,x=>x.length?fi(sm(x)/x.length):DIV),
    MIN:a=>ag(a,x=>x.length?Math.min(...x):0),
    MAX:a=>ag(a,x=>x.length?Math.max(...x):0),
    COUNT:a=>{let n=0;for(const x of a){const q=rt(x);for(const v of q?cs(q):[ev(x)])if(typeof v==='number'||(!q&&(typeof v==='boolean'||(typeof v==='string'&&!ie(N(v))))))n++;}return n;},
    IF:a=>{if(!ac(a,2,3))return VAL;const c=B(ev(a[0]));return ie(c)?c:c?ev(a[1]):a.length===3?ev(a[2]):false;},
    VLOOKUP:a=>{if(!ac(a,3,4))return VAL;const v=ev(a[0]);if(ie(v))return v;if(v===null)return NA;const q=rt(a[1]);if(!q)return VAL;const c=wn(a[2]);if(ie(c))return c;const p=a.length===4?B(ev(a[3])):true;if(ie(p))return p;if(c<1)return VAL;if(c>q[3]-q[1]+1)return REF;const k=L(v,cs([2,q[1],q[2],q[1],q[4]]),p?1:0);return k<0?NA:cv(q[1]+c-1,q[2]+k);},
    INDEX:a=>{if(!ac(a,2,3))return VAL;const q=rt(a[0]);if(!q)return VAL;let r=wn(a[1]),c=1;if(ie(r))return r;if(a.length===3){c=wn(a[2]);if(ie(c))return c;}else if(q[2]===q[4]&&q[3]>q[1]){c=r;r=1;}return r<1||c<1?VAL:r>q[4]-q[2]+1||c>q[3]-q[1]+1?REF:cv(q[1]+c-1,q[2]+r-1);},
    MATCH:a=>{if(!ac(a,2,3))return VAL;const v=ev(a[0]);if(ie(v))return v;if(v===null)return NA;const q=rt(a[1]);if(!q)return VAL;let t=a.length===3?wn(a[2]):1;if(ie(t))return t;t=Math.sign(t);if(q[2]!==q[4]&&q[1]!==q[3])return NA;const k=L(v,cs(q),t);return k<0?NA:k+1;},
    CONCAT:a=>{let s='';for(const x of a){const q=rt(x);for(const v of q?cs(q):[ev(x)]){const t=T(v);if(ie(t))return t;s+=t;}}return s;},
    LEFT:a=>sd(a,1),RIGHT:a=>sd(a,0),
    LEN:a=>{if(!ac(a,1,1))return VAL;const t=T(ev(a[0]));return ie(t)?t:t.length;},
    DATE:a=>{if(!ac(a,3,3))return VAL;const p=a.map(wn);for(const v of p)if(ie(v))return v;const[y,m,d]=p;if(y<1900||y>9999)return NUM;const s=S(y,m,d);return !Number.isFinite(s)||s<61||s>2958465?NUM:s;},
    YEAR:a=>pt(a,0),MONTH:a=>pt(a,1),DAY:a=>pt(a,2),
  };
  const ev=n=>n[0]===0?n[1]:n[0]===2?cv(n[1],n[2]):n[0]===9?VAL:n[0]===3?NAM:n[0]===4?(G[n[1]]?G[n[1]](n[2]):NAM):n[0]===5?(()=>{const v=ev(n[2]);return n[1]==='+'?v:(x=>ie(x)?x:-x||0)(N(v));})():n[0]===6?((x)=>ie(x)?x:x/100)(N(ev(n[1]))):bi(n[1],ev(n[2]),ev(n[3]));
  const bi=(op,a,b)=>{
    if(op==='&'){const s=T(a),t=T(b);return ie(s)?s:ie(t)?t:s+t;}
    if('=<>'.includes(op[0])){if(a===null)a=typeof b==='number'?0:typeof b==='string'?'':false;if(b===null)b=typeof a==='number'?0:typeof a==='string'?'':false;if(ie(a))return a;if(ie(b))return b;const o=O(a,b);return op==='='?o===0:op==='<>'?o!==0:op[1]==='='?(op[0]==='<'?o<=0:o>=0):op[0]==='<'?o<0:o>0;}
    const x=N(a),y=N(b);if(ie(x))return x;if(ie(y))return y;
    const r={'+':x+y,'-':x-y,'*':x*y}[op];if(r!==undefined)return fi(r);
    if(op==='/')return y===0?DIV:fi(x/y);
    if(!x&&!y)return NUM;if(!x&&y<0)return DIV;
    return fi(Math.pow(x,y));};
  return fs.map(f=>f.ref+'\t'+fm(cv(f.c,f.r))+'\n').join('');
};
for(const id of f.readdirSync(I).sort()){try{f.mkdirSync(U+'/'+id,{recursive:true});f.writeFileSync(U+'/'+id+'/values.txt',sv(f.readFileSync(I+'/'+id+'/workbook.txt','utf8')));}catch{}}
