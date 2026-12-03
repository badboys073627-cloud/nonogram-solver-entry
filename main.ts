import{mkdirSync as M,readdirSync as D,readFileSync as R,writeFileSync as W}from'node:fs'
import{join as J}from'node:path'
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',U8=Uint8Array,F8=Float64Array,I16=Int16Array
let Wd,Ht,rt,ct,FF,FB,bk,bn,bb,bc,bf,bel,rs,cs,mn,work
function tb(b){
const k=b.length,o=[];let S=k+1
for(let j=0;j<k;j++){o.push(S);S+=b[j]-1}
const B=S;S+=k
const a=new I16(S).fill(-1),e=new I16(S).fill(-1)
for(let j=0;j<=k;j++){e[j]=j;if(j<k)a[j]=b[j]<2?B+j:o[j]}
for(let j=0;j<k;j++){e[B+j]=j+1
for(let t=1;t<b[j];t++){const s=o[j]+t-1;a[s]=t+1==b[j]?B+j:s+1}}
return[S,a,e,k]}
function slv(c,n,t){
const[S,a,e,k]=t
if(++work>6e4)return -1
FF.fill(0,0,(n+1)*S);FF[0]=1
for(let i=0;i<n;i++){
const v=c[i],p=i*S,q=p+S
for(let s=0;s<S;s++)if(FF[p+s]){
if(v!=2&&a[s]>=0)FF[q+a[s]]=1
if(v!=1&&e[s]>=0)FF[q+e[s]]=1}}
bk.fill(0);bk[k]=1;bk[S-1]=1
for(let i=n-1;i>=0;i--){
const v=c[i],p=i*S;let f=0,d=0
bn.fill(0)
for(let s=0;s<S;s++){
const x=a[s],y=e[s],u=v!=2&&x>=0&&bk[x],w=v!=1&&y>=0&&bk[y]
if(u||w)bn[s]=1
if(FF[p+s]){if(u)f=1;if(w)d=1}}
if(!f&&!d)return -1
c[i]=f&&d?0:f?1:2
const z=bk;bk=bn;bn=z}
return 0}
function prop(g,st){
while(st.length){
const v=st.pop(),hz=v<0,x=hz?~v:v,n=hz?Ht:Wd,T=hz?ct:rt
for(let j=0;j<n;j++)bf[j]=hz?g[j*Wd+x]:g[x*Wd+j]
if(slv(bf,n,T[x])<0)return 0
for(let j=0;j<n;j++){
const i=hz?j*Wd+x:x*Wd+j
if(bf[j]!=g[i]){g[i]=bf[j];st.push(hz?j:~j)}}}
return 1}
function marg(c,n,t,w,out){
const[S,a,e,k]=t
FB.fill(0,0,(n+1)*S);FB[0]=1
for(let i=0;i<n;i++){
const z=c[i]==1?1:c[i]==2?0:w[i],p=i*S,q=p+S
for(let s=0;s<S;s++){const v=FB[p+s]
if(!v)continue
if(a[s]>=0)FB[q+a[s]]+=v*z
if(e[s]>=0)FB[q+e[s]]+=v*(1-z)}}
bb.fill(0);bb[k]=1;bb[S-1]=1
for(let i=n-1;i>=0;i--){
const z=c[i]==1?1:c[i]==2?0:w[i],p=i*S;let u=0,d=0
for(let s=0;s<S;s++){const f=FB[p+s]
if(!f)continue
if(a[s]>=0)u+=f*z*bb[a[s]]
if(e[s]>=0)d+=f*(1-z)*bb[e[s]]}
d+=u
out[i]=d>0?u/d:z
bc.fill(0)
for(let s=0;s<S;s++){
if(a[s]>=0)bc[s]+=z*bb[a[s]]
if(e[s]>=0)bc[s]+=(1-z)*bb[e[s]]}
bb.set(bc)}}
function bp(g){
const N=Wd*Ht,Mr=new F8(N).fill(1),Mc=new F8(N).fill(1),lc=new U8(mn),lw=new F8(mn),lo=new F8(mn)
bel=new F8(N)
const ow=new F8(mn),pass=(T,n1,n2,msg,oth,hz)=>{
for(let li=0;li<n1;li++){
for(let j=0;j<n2;j++){const i=hz?j*Wd+li:li*Wd+j;lc[j]=g[i];const d=(rs[hz?j:li]+cs[hz?li:j])/2,o=d/(1-d)*oth[i];ow[j]=o;lw[j]=o/(1+o)}
marg(lc,n2,T[li],lw,lo)
for(let j=0;j<n2;j++){const i=hz?j*Wd+li:li*Wd+j
msg[i]=Math.min(1e6,Math.max(1e-6,lo[j]/(1-lo[j])/ow[j]))}}}
for(let r=0;r<50;r++){pass(rt,Ht,Wd,Mr,Mc,0);pass(ct,Wd,Ht,Mc,Mr,1)}
for(let i=0;i<N;i++){const d=(rs[i/Wd|0]+cs[i%Wd])/2,o=d/(1-d)*Mr[i]*Mc[i];bel[i]=o/(1+o)}}
function dfs(g){
let z=-1,bs=-1
for(let i=0;i<g.length;i++)if(!g[i]){const s=Math.abs(bel[i]-0.5);if(s>bs){bs=s;z=i}}
if(z<0)return g
const f=bel[z]>0.5?1:2
for(const v of[f,3-f]){
const h=g.slice();h[z]=v
if(prop(h,[z/Wd|0,~z%Wd])){const r=dfs(h);if(r)return r}}
return null}
for(const id of D(I)){
const L=R(J(I,id,'puzzle.txt'),'utf8').split('\n')
const[w,h]=L[0].split(' ').map(Number);Wd=w;Ht=h;mn=Math.max(w,h)
const cl=s=>s=='0'||!s?[]:s.split(' ').map(Number),rc=[],cc=[]
for(let y=0;y<h;y++)rc.push(cl(L[1+y]))
for(let x=0;x<w;x++)cc.push(cl(L[1+h+x]))
rt=rc.map(tb);ct=cc.map(tb)
let ms=0;for(const t of[...rt,...ct])ms=Math.max(ms,t[0])
FF=new U8((mn+1)*ms);FB=new F8((mn+1)*ms);bk=new U8(ms);bn=new U8(ms);bb=new F8(ms);bc=new F8(ms);bf=new U8(mn)
rs=rc.map(c=>c.reduce((s,v)=>s+v,0)/w);cs=cc.map(c=>c.reduce((s,v)=>s+v,0)/h);work=0
let g=new U8(w*h);const st=[]
for(let i=0;i<h+w;i++)st.push(i<h?i:~(i-h))
if(prop(g,st)&&g.includes(0)){bp(g);const r=dfs(g);if(r)g=r}
M(J(O,id),{recursive:true})
W(J(O,id,'solution.txt'),[...g].map(v=>v==1?'#':'.').join('').replace(new RegExp('(.{'+w+'})','g'),'$1\n'))}
