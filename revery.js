
(()=>{'use strict';
const {sin,cos,atan2,asin,abs,floor,ceil,max,min,hypot,sqrt,exp,PI,pow}=Math,TAU=PI*2,cl=(a,l=0,h=1)=>max(l,min(h,a)),mix=(a,b,t)=>a+(b-a)*t,sm=(l,h,x)=>{let t=cl((x-l)/(h-l));return t*t*(3-2*t)},plus=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),mul=(a,k)=>a.map(v=>v*k),dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],unit=a=>mul(a,1/(hypot(...a)||1)),cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],lerp=(a,b,t)=>a.map((v,i)=>mix(v,b[i],t)),up=[0,1,0];
let seed=75493;function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296}
const rr=(a,b)=>mix(a,b,rand()),pick=a=>a[floor(rand()*a.length)],C=n=>Array.isArray(n)?n:[(n>>16)/255,(n>>8&255)/255,(n&255)/255],col=(n,k=1)=>mul(C(n),k);
let potsStart,potsEnd,chapelDone,chapelCloud,loungers,planters,cafeNorth,cafeNorthEnd,coveChairs,coveTrees;let loungeEnd=0,cafeEnd=0;let buf=new Float32Array(2**22),len=0,gauss=[],worldEnd=0,eventEnd=0,geoEnd=0,decorStart=0,blocks=[],pads=[],paths=[],keep=[],lights=[],origin=[0,0,0],angle=0;
function rot(x,y,z,a){return [cos(a)*x+sin(a)*z,y,cos(a)*z-sin(a)*x]}
function pt(x,y,z){return plus(origin,rot(x,y,z,angle))}
function frame(x,y,z,a,f){let o=origin,b=angle;origin=pt(x,y,z);angle+=a;f();angle=b;origin=o}
function local(x,z,a){let X=x-a[0],Z=z-a[2];return [X*cos(a[3])-Z*sin(a[3]),X*sin(a[3])+Z*cos(a[3])]}
function rect(arr,x,y,z,w,d,a=0){let q=[...pt(x,y,z),angle+a,w*.5,d*.5];arr.push(q);return q}
function pad(x,y,z,w,d,a=0){return rect(pads,x,y,z,w,d,a)}
function block(x,z,w,d,a=0){let r=rect(blocks,x,0,z,w,d,a);r.push(len>=worldEnd&&worldEnd>0?1:0)}
function dist(x,z,r){let [u,v]=local(x,z,r);return max(abs(u)-r[4],abs(v)-r[5])}
function tri(a,b,c,k,m=0,n=null){
 let u=n||unit(cross(sub(b,a),sub(c,a))),cc=C(k);
 if(len+30>=buf.length){let b2=new Float32Array(buf.length*2);b2.set(buf);buf=b2}
 for(let p of [a,b,c]){buf[len++]=p[0];buf[len++]=p[1];buf[len++]=p[2];buf[len++]=u[0];buf[len++]=u[1];buf[len++]=u[2];buf[len++]=cc[0];buf[len++]=cc[1];buf[len++]=cc[2];buf[len++]=m}
}
function quad(a,b,c,d,k,m=0){
 if(!worldEnd&&m!==45&&m!==46&&m!==47&&m!==48&&m!==3){
  let E=(a,b)=>Math.max(abs(a[0]-b[0]),abs(a[1]-b[1]),abs(a[2]-b[2]));
  let s=m===6?.51:m===2?1.32:2.33;
  let u=ceil(max(E(a,b),E(d,c))/s),v=ceil(max(E(a,d),E(b,c))/s);
  if(u>1||v>1){
   u=max(1,u);v=max(1,v);
   for(let j=0;j<v;j++){
    let p=lerp(a,d,j/v),q=lerp(b,c,j/v),r=lerp(a,d,(j+1)/v),t=lerp(b,c,(j+1)/v);
    for(let i=0;i<u;i++){
     let A=lerp(p,q,i/u),B=lerp(p,q,(i+1)/u),D=lerp(r,t,i/u),C=lerp(r,t,(i+1)/u);
     tri(A,B,C,k,m);tri(A,C,D,k,m)
    }
   }return
  }
 }
 tri(a,b,c,k,m);tri(a,c,d,k,m)
}

function rvChamfer(x,y,z,w,h,d,c,m,a){
 let ext=[w*.5,h*.5,d*.5],thin=min(...ext);
 let r=min(.016,thin*.098);
 const corners=[-1,1],p=(i,j,k)=>pt(x+i*cos(a)+k*sin(a),y+j,z+k*cos(a)-i*sin(a));
 function V(sign,i){
  return p(...ext.map((n,j)=>sign[j]*(j===i?n:n-r)))
 }
 function mk(a,b,c1,d1){quad(a,b,c1,d1,c,m)}
 for(let i=0;i<3;i++)for(let side of corners){
   let j=(i+1)%3,k=(i+2)%3;
   function v(t,u,f=i){let z=[];z[i]=side;z[j]=t;z[k]=u;return V(z,f)}
   mk(v(-1,-1),v(1,-1),v(1,1),v(-1,1));
   for(let b of corners)mk(v(b,-1),v(b,1),v(b,1,j),v(b,-1,j))
 }
 for(let a of corners)for(let b of corners)for(let d of corners){
   let l=[a,b,d];tri(V(l,0),V(l,1),V(l,2),c,m)
 }
}
function box(x,y,z,w,h,d,c,m=0,a=0){
 if(!worldEnd&&m!==6&&(m===4||m===0||m===55||m===54)&&min(w,h,d)>.062&&max(w,h,d)>.25&&max(w,h,d)<5.4)
   return rvChamfer(x,y,z,w,h,d,c,m,a);

 let f=(i,j,k)=>pt(x+(i*w*cos(a)+k*d*sin(a))*.5,y+j*h*.5,z+(k*d*cos(a)-i*w*sin(a))*.5);
 let A=f(-1,-1,-1),B=f(1,-1,-1),D=f(-1,-1,1),E=f(1,-1,1),F=f(-1,1,-1),G=f(1,1,-1),H=f(-1,1,1),I=f(1,1,1);
 quad(A,F,G,B,c,m);quad(B,G,I,E,c,m);quad(E,I,H,D,c,m);quad(D,H,F,A,c,m);quad(F,H,I,G,c,m);quad(A,B,E,D,c,m)
}
function line(a,b,r,k,n=6,m=0,r2=r){
 a=pt(...a);b=pt(...b);let smNorm=n>=6&&r>.009;
 if(r>.06&&n>=7)n=max(n,r>.175?22:14);
 let axis=unit(sub(b,a)),u=unit(cross(axis,abs(axis[1])<.9?up:[1,0,0])),v=cross(axis,u),p=plus(a,mul(u,r)),q=plus(b,mul(u,r2));
 for(let j=1;j<=n;j++){let t=j*TAU/n,w=plus(mul(u,cos(t)),mul(v,sin(t))),P=plus(a,mul(w,r)),Q=plus(b,mul(w,r2));quad(p,P,Q,q,k,m);
 if(smNorm){
 let prev=unit(plus(sub(p,a),mul(axis,(r-r2)*r/max(.001,hypot(...sub(b,a))))));
 let next=unit(plus(w,mul(axis,(r-r2)/max(.001,hypot(...sub(b,a))))));
 for(let d=0;d<6;d++){let h=len-57+d*10,rn=(d===0||d===3||d===5)?prev:next;buf[h]=rn[0];buf[h+1]=rn[1];buf[h+2]=rn[2]}
 }
 tri(b,q,Q,k,m);p=P;q=Q}
}
function cyl(x,y,z,r,h,c,n=10,m=0,r2=r){line([x,y,z],[x,y+h,z],r,c,n,m,r2)}
function splat(x,y,z,sx,sy,sz,k,alpha=.87){gauss.push(...pt(x,y,z),sx,sy,sz,...C(k),alpha)}
const stone=0xaf9075,sand=0xdfc9aa,cream=0xfff3da,plaster=0xe7ceb1,tile=0xe1ceb5,wood=0x886045,beam=0x523528,iron=0x433832,glass=0x465b5c,linen=0xfff5df,cushion=0xc98860;

// A shoot grows in a real orientation. UV corners of a single-channel, 4×4
// foliage sampler fit in the low bits of the material number. Each plate is
// independent of the camera so silhouettes, lighting and cast shadows agree.
function botShoot(p,a,e,roll,length,width,k,id) {
 const c=cos(a),s=sin(a),h=cos(e),v=sin(e),d=cos(roll),b=sin(roll);
 const tx=p[0]+c*h*length,ty=p[1]+v*length,tz=p[2]+s*h*length;
 const wx=(-s*d-c*v*b)*width*.5,wy=h*b*width*.5,wz=(c*d-s*v*b)*width*.5;
 let first=len;
 quad(pt(p[0]-wx,p[1]-wy,p[2]-wz),pt(p[0]+wx,p[1]+wy,p[2]+wz),pt(tx+wx,ty+wy,tz+wz),pt(tx-wx,ty-wy,tz-wz),k,47);
 let uv=47+((id%4)+8*floor(id/4))/128;
 // Order is lower left, lower right, upper right, lower left, upper right, upper left.
 for(let j=0;j<6;j++){
  const i=first+j*10,base=j===0||j===1||j===3;
  buf[i+9]=uv+(base?8/128:0)+(j===1||j===2||j===4?1/128:0);
  if(base){buf[i+6]*=.65;buf[i+7]*=.67;buf[i+8]*=.68}
 }
}
// Preserve the legacy random stream so moving leaves never moves the shore,
// guests or interiors, even if sample counts change.
function botRestore(prev,n){seed=prev;for(let j=0;j<n;j++)rand()}
function botRosette(x,y,z,s,k,n=12){
 let start=rr(0,TAU);
 for(let i=0;i<n;i++){
  const a=start+2.4*i,v=i/n,lean=mix(.16,1.48,v)+rr(-.13,.14);
  let u=s*rr(.68,1.09),w=u*(.056+.067*(1-v)),c=cos(a),b=sin(a),r=cos(lean)*u,h=sin(lean)*u;
  let A=pt(x,y,z),B=pt(x+c*r*.58-b*w,y+h*.54+u*.175,z+b*r*.58+c*w),C0=pt(x+c*r*.58+b*w,y+h*.54+u*.175,z+b*r*.58-c*w);
  let D=pt(x+c*r,y+h-.17*u*(1-v),z+b*r),E=pt(x+c*r*.58,y+h*.54+u*.15,z+b*r*.58);
  const mid=col(k,rr(.84,1.17)),dark=col(mid,.81);
  tri(A,B,E,dark,48);tri(E,B,D,mid,48);tri(A,E,C0,mid,48);tri(E,D,C0,col(mid,1.11),48)
 }
}
function botScrub(x,y,z,r,k,n,tip=false){
 let a0=rr(0,TAU),w=rr(.71,1.25),h=rr(.79,1.24);
 for(let i=0;i<n;i++){
  const a=a0+2.39996*i+rr(-.19,.19),l=sqrt((i+.5)/n),h1=sqrt(1-l*l);
  let L=r*rr(.72,1.14),p=[x+.38*r*l*cos(a),y-.07*r+.18*r*h1,z+.38*r*l*sin(a)];
  let ac=a+rr(-.52,.52),e=.38+h1*1.12,brush=rr(.65,1.19)+.13*h1;
  let t=col(k,brush),id=(tip&&i%5===1?12:4)+floor(rand()*4);
  const closeUp=n>=24&&r>.59;
  let length=L*(1.04-.19*l)*h*(closeUp?.76:1.);
  botShoot(p,ac,e,rr(-1.22,1.22),length,L*w*(closeUp?.55:.78),t,id);
  if(closeUp&&i%3!==0){
    let st=length*rr(.53,.84),tipPos=plus(p,[cos(ac)*cos(e)*st,sin(e)*st,sin(ac)*cos(e)*st]);
    botShoot(tipPos,ac+rr(-.58,.58),e+rr(-.5,.4),rr(-1.47,1.47),r*rr(.28,.65),r*rr(.29,.49),col(k,rr(.84,1.46)),floor(rr(0,8)));
  }
 }
 // Tint the occluded core very gently. Peripheral detail is cut foliage.
 for(let i=0;i<5;i++){
  const a=a0+i*2.39,l=rr(.22,.44)*r;
  splat(x+cos(a)*l,y+.27*r,z+sin(a)*l,.18*r,.175*r,.18*r,col(k,.56),.43);
 }
}
function bush(x,y,z,r,k=0x788047,n=22){
 let prev=seed;
 let chapelArea=n===35||n===55,far=n===18&&(x>28||x< -91||abs(z)>79);
 let hue=pick([0x5d673e,0x646e53,0x565927,0x6f7442,0x636e4b,0x596237]);
 let tone=col(lerp(C(k),C(hue),.43),far?1.26:1.101);
 if(n===18&&rand()<.22){
  let angle0=rr(0,TAU),rust=pick([0x99925d,0xaf9965,0xa2915d,0xa3986e,0xbbab7e]);
  for(let i=0;i<10;i++){
   let a=angle0+i*2.4;
   botShoot([x+.23*r*cos(a),y,z+.23*r*sin(a)],a,rr(.7,1.72),rr(-1,1),r*rr(.47,.91),r*rr(.54,1.07),col(rust,rr(.73,1.1)),8+i%4)
  }
  if(!far&&r>1.05)botRosette(x,y,z,.49*r,0x697555,12)
 }else{
  botScrub(x,y,z,r,tone,chapelArea?46:far?13:n>=30?29:24,rand()<.36)
 }
 botRestore(prev,n*6)
}
function botBole(p,widths,sides,base){
 let previous=[],phase=rr(0,TAU);
 for(let q=0;q<p.length;q++){
  const ring=[],w=widths[q];
  for(let i=0;i<sides;i++){
   const a=phase+i*TAU/sides+q*.079;
   const rad=w*(1+.16*sin(a*5+q*.49)+.11*cos(a*7-q*.27));
   ring.push(pt(p[q][0]+rad*cos(a),p[q][1],p[q][2]+rad*sin(a)))
  }
  if(q>0)for(let i=0;i<sides;i++){
   const j=(i+1)%sides;
   quad(previous[i],ring[i],ring[j],previous[j],col(base,.96+.16*cos(i*2.04)+rr(-.052,.052)),4)
  }
  previous=ring
 }
}
function botOlive(x,y,z,r,mini=false){
 let bark=pick([0x6c5a48,0x786855,0x6e6253,0x675949]),a0=rr(0,TAU);
 let tiltX=.17*r*cos(a0),tiltZ=.17*r*sin(a0),lt=rr(.98,1.23),fat=mini?.61:1;
 const trunk=[[x,y-.05*r,z],[x+.014*r,y+.13*r,z],[x+tiltX*.51,y+.4*r,z-.09*r],[x+tiltX*.93,y+.66*r,z+tiltZ*.49],[x+tiltX,y+.96*r,z+tiltZ],[x+tiltX*.81,y+1.23*r,z+tiltZ*1.25]];
 botBole(trunk,[.164,.137,.106,.091,.087,.054].map(v=>v*r*fat),mini?8:13,bark);
 const palette=pick([[0x6f784d,0x869068,0x67704a,0x9ea17c],[0x656e4e,0x535f3b,0x76835b,0x969e78],[0x52603c,0x808862,0x727c4d,0x838963]]);
 let prim=mini?4:6;
 for(let j=0;j<prim;j++){
  let a=a0+j*2.399+rr(-.37,.37),rad=j===prim-1?.34:rr(.59,1.31);
  let U=unit([cos(a),0,sin(a)]),A=trunk[j%2?4:5],B=plus(A,[U[0]*rad*r*.47,r*rr(.37,.73),U[2]*rad*r*.48]);
  let D=[x+U[0]*rad*r,y+(2.53*lt-.55*rad+rr(-.33,.16))*r,z+U[2]*rad*r];
  line(A,B,r*.067*fat,bark,6,4,.041*r*fat);line(B,D,.041*r*fat,bark,5,4,.017*r*fat);
  let count=mini?4:7;
  for(let i=0;i<count;i++){
   let b=a+i*2.399+rr(-.45,.45),r1=rr(.22,.57)*r,h=rr(.13,.5)*r;
   let P=i===0?B:lerp(B,D,rr(.47,1)),Q=plus(P,[r1*cos(b),h,r1*sin(b)]);
   let c=pick(palette);
   line(P,Q,r*.016*fat,bark,3,4,.004*r);
   let N=mini?7:13;
   for(let f=0;f<N;f++){
    const th=b+f*2.399,dist=sqrt((f+.5)/N),elev=1.42-1.6*dist+rr(-.19,.48);
    const l=rr(.39,.76)*r,site=f%4?Q:lerp(P,Q,rr(.2,.82));
    botShoot(site,th,elev,rr(-1.43,1.43),l,l*rr(.61,.95),col(c,(i===0?.81:1)*rr(.88,1.26)),floor(rand()*4))
   }
   if(!mini&&i>=3){
    let h0=rr(.012,.035)*r;
    for(let d=0;d<3;d++){
     let u=b+d*2.399,base=pt(...Q),fin=pt(Q[0]+.2*r*cos(u),Q[1]+rr(.08,.19)*r,Q[2]+.2*r*sin(u));
     let mid=lerp(base,fin,.49),k0=col(c,rr(.82,1.2));
     quad(base,plus(mid,[0,h0,0]),fin,sub(mid,[0,h0*.62,0]),k0,48)
    }
   }
  }
 }
}
function tree(x,y,z,r=1){
 const prev=seed;
 if(x>=40){
  let A=[x,y-.15,z],B=[x+.14*r,y+1.24*r,z],a0=rr(0,TAU);
  line(A,B,.141*r,0x675743,5,4,.069*r);
  for(let i=0;i<6;i++){
   let a=a0+i*2.39,rad=(i?rr(.51,1.06):0)*r;
   const P=[x+rad*cos(a),y+rr(1.63,2.4)*r,z+rad*sin(a)];
   line(B,P,r*.047,0x725f51,3,4,r*.012);
   for(let j=0;j<8;j++){
    const b=a+j*2.4;
    botShoot(P,b,rr(-.43,1.78),rr(-1.44,1.44),rr(.64,.99)*r,rr(.72,1.21)*r,pick([0x919057,0x8c8854,0x878e5b,0x8e8959]),floor(rr(4,8)))
   }
   splat(...P,.34*r,.277*r,.34*r,0x5b603e,.69)
  }
 }else{
  // Locate the gateway olives outside both shoulders of the access drive.
  const gate=x>14&&x<16;
  if(gate){y=z<0?25:23.62;if(z>0&&z<4)z+=.44;r*=.96}
  botOlive(x,y,z,r);
 }
 botRestore(prev,1170)
}
function botJar(x,y,z,s,slim,color,open=true){
 // Wheel-thrown Cretan pithoi. Variable profile around lip, shoulder and foot.
 const profile=slim?[[.078,.001],[.082,.008],[.088,.042],[.1,.105],[.141,.249],[.185,.403],[.196,.51],[.189,.592],[.16,.65],[.123,.677],[.076,.698],[.055,.709],[.054,.779],[.06,.782],[.062,.799],[.058,.806],[.043,.806],[.042,.781],[.043,.697]]:[[.138,.004],[.161,.004],[.169,.043],[.176,.062],[.227,.163],[.271,.322],[.291,.459],[.292,.54],[.28,.6],[.269,.62],[.271,.632],[.284,.645],[.285,.661],[.279,.671],[.252,.673],[.239,.658],[.241,.634],[.249,.565]];
 let last=[],norm=[],N=slim?26:20;
 const phase=rr(0,TAU);
 for(let j=0;j<profile.length;j++){
  let ring=[],nr=[],a=profile[max(0,j-1)],b=profile[min(j+1,profile.length-1)];
  for(let i=0;i<N;i++){
   let t=i*TAU/N,rad=profile[j][0]*s*(1+.014*cos(3*t+phase)+.008*sin(6*t+phase));
   ring.push(pt(x+rad*cos(t),y+profile[j][1]*s,z+rad*sin(t)));
   nr.push(unit(rot((b[1]-a[1])*cos(t),a[0]-b[0],(b[1]-a[1])*sin(t),angle)))
  }
  if(j>0)for(let i=0;i<N;i++){
   let k=(i+1)%N,ci=j>=profile.length-2?.57:j<=3?.83:1;
   let i0=len;
   quad(last[i],ring[i],ring[k],last[k],col(color,ci*rr(.989,1.01)),49);
   for(let [q,n] of [norm[i],nr[i],nr[k],norm[i],nr[k],norm[k]].entries()){
    const k0=i0+q*10;buf[k0+3]=n[0];buf[k0+4]=n[1];buf[k0+5]=n[2]
   }
  }
  last=ring;norm=nr;
 }
 for(let i=0;i<N;i++)tri(last[i],last[(i+1)%N],pt(x,y+profile.at(-1)[1]*s,z),open?0x362a1e:0x493227);
}
function pot(x,y,z,s=1){
 const prev=seed;
 if(x===9.27&&abs(z)>2){
  if(z<0){
   botJar(x+.06,y,z+.29,s*1.18,true,0xcac1b2);botJar(x+.43,y,z+.78,s*.89,true,0xb6ab99)
  }else{
   botJar(x,y,z-.03,s*.86,false,0x9f8465);botRosemary(x,y+.51*s,z,s*.57)
  }
 }else{
  const c=pick([0xb59a7d,0xc6ac8b,0xb1997c,0x9c8060]);
  botJar(x,y,z,s,false,c);
  if(s<.7)botRosemary(x,y+.565*s,z,s*.78);
  else if(x===1.33)botRosette(x,y+.565*s,z,s*.485,0x718269,20);
  else if(x===-3.69&&z!==-8&&z!==13)botRosemary(x,y+.565*s,z,s*.67);
  else botOlive(x,y+.563*s,z,s*rr(.47,.61),true)
 }
 botRestore(prev,240)
}
function botRosemary(x,y,z,s){
 let a0=rr(0,TAU);
 for(let i=0;i<46;i++){
  let a=a0+2.39*i,r=s*rr(.03,.24),l=rr(.39,.94)*s;
  botShoot([x+r*cos(a),y,z+r*sin(a)],a,rr(.66,1.63),rr(-1.18,1.18),l,l*.72,pick([0x596543,0x74825c,0x8e9265,0x8d995d]),pick([12,13,14,15]))
 }
}

function botHabitat(){
 const prev=seed;
 seed=1522718;
 function bunch(x,y,z,r,pale=false){
  const hue=pale?pick([0xc2aa76,0xbab487,0xab9d67,0xb3a571]):pick([0x808251,0x818452,0x9a9455,0xa9a06b]);
  const a=rr(0,TAU);
  for(let i=0;i<6;i++)botShoot([x,y,z],a+2.39*i,rr(.84,1.63),rr(-1.3,1.3),r*rr(.68,1.12),r*rr(.64,.99),col(hue,rr(.77,1.17)),floor(rr(8,12)))
 }
 // Coastal planting sits on actual grade outside pad and path footprints.
 for(let [a,b,w] of paths){
  const dx=b[0]-a[0],dz=b[2]-a[2],distSq=hypot(dx,dz);
  if(distSq<.04||abs(a[2])>84||a[0]< -98||a[0]>37)continue;
  for(let j=0;j<distSq*2.15;j++){
   let t=rand(),margin=(w+rr(.27,1.48))*(rand()<.5?-1:1)/distSq,x=a[0]+t*dx+margin*dz,z=a[2]+t*dz-margin*dx;
   if(pads.some(p=>dist(x,z,p)<.21))continue;
   let y=alt(x,z);
   if(y<1.78||abs(y-mix(a[1],b[1],t))>1.82)continue;
   if(paths.some(p=>nearest(x,z,p)[0]<.23))continue;
   if(rand()<.15)botRosette(x,y-.07,z,rr(.27,.61),pick([0x637052,0x747c5d,0x57644e]),10);
   else if(rand()<.22)botScrub(x,y-.09,z,rr(.39,.91),pick([0x6a764c,0x757347,0x5d683b]),13,true);
   else bunch(x,y-.056,z,rr(.21,.89),rand()<.5)
  }
 }
 // Silvery branches and fine roots in the rock pockets flanking St Anthony's.
 frame(...chap,ca,()=>{
  for(let side of [-1,1])for(let i=0;i<8;i++){
   let x=side*rr(2.22,3.8),z=rr(-.71,-.28),y=rr(3.12,4.27);
   let A=[x,y,z],r0=rr(.014,.038),bark=pick([0x93806a,0x827260,0x786855,0x8a7a5a]);
   for(let j=0;j<7;j++){
    const B=[side*max(2.19,abs(A[0])+rr(-.21,.17)),A[1]+rr(-.27,.063),min(.18,A[2]+rr(.025,.16))];
    line(A,B,r0,bark,4,4,r0*.795);
    if(j>=2){
     const u=[side*max(2.15,abs(B[0])+rr(-.14,.095)),B[1]-.14,B[2]+rr(.015,.086)];
     line(B,u,r0*.64,bark,3,4,.002);
     if(rand()<.21)botShoot(B,rr(-1,1),rr(-.87,-.37),rr(-.45,.38),.32,.23,0x687045,floor(rr(1,7)))
    }
    A=B;r0*=.795;
   }
  }
 });
 // Mountain scrub, softly graduating to smaller forms towards the shore.
 for(let i=0;i<1250;i++){
  const z=rr(-108,143),x=rr(-135,134),y=alt(x,z),k=offX+Math.round(x)+(Math.round(z)+offZ)*G;
  if(clearance[k]<.8||y<1.91||x< -91&&abs(z-59)<10)continue;
  const r=x>27||z>94?rr(1.47,3.54):rr(.42,1.81);
  if(rand()<.78)botScrub(x,y-.21,z,r,pick([0x897f50,0x8c8f62,0x82744d,0x53603b,0x7d824e]),12);
  else bunch(x,y-.22,z,r,true)
 }
 seed=prev
}
function rock(x,y,z,w,h,d,k){
 // 14 draws per stone keeps later building and path decoration repeatable.
 let st=seed;
 for(let j=0;j<14;j++)rand();
 function u(){st=(Math.imul(st,22695477)+1)>>>0;return st/4294967296}
 let peb=w<.35,wet=x< -78&&z>37&&z<82,shore=wet&&x< -94&&z>50&&z<69;
 let near=wet||x> -96&&x<38&&z> -71&&z<94;
 let ornate=shore&&w>.35||angle!==0||wet&&w>1.3;
 let type=peb?45:3;
 let n=ornate?10:wet?8:near?7:6,nr=ornate?4:near?3:2;
 if(peb&&w<.085){n=6;nr=2}
 let a0=u()*TAU,ae=(u()-.5)*.81,dc=cos(ae),ds=sin(ae),ts=(u()-.5)*.42,tt=(u()-.5)*.37;
 let slope=peb?.09:.18,bevel=(.36+.56*u()),spread=peb?.06:.23;
 let blend=peb?.94:.60+u()*.26,color=C(k);
 let section=peb?[[-.78,.74,-.45],[.26,.98,.17],[.78,.64,.65]]:nr===4?[[-1,.96,-.24],[.24,1,.04],[.66,.86,.27],[.91,.54,.79]]:[[-1,.99,-.21],[.33,.98,.10],[.83,.69,.64]];
 if(nr===2)section=peb?[[-.63,1,-.28],[.48,.88,.4]]:[[-1,1,-.25],[.64,.84,.38]];
 let parts=[],axes2=[];
 for(let i=0;i<n;i++){
 let ang=a0+(i+(u()-.5)*.47)*TAU/n,xx=cos(ang),zz=sin(ang);
 let r=1+spread*(u()-.56)+(peb?0:.19)*(1-Math.max(abs(xx),abs(zz)));
 axes2.push([xx*r,zz*r,ts*xx+tt*zz+(u()-.5)*slope]);
 }
 function vertex(x1,z1,t,ny,shade){
 let tx=x1*w+ts*t*w*.42,tz=z1*d+tt*t*d*.42;
 let point=pt(x+tx*dc-tz*ds,y+t*h,z+tx*ds+tz*dc);
 let nx=x1*(1-ny*ny)/w,nz=z1*(1-ny*ny)/d;
 let normal=unit(rot(nx*dc-nz*ds,ny/h,nx*ds+nz*dc,angle));
 return [point,normal,shade]
 }
 for(let [lev,rad,ny] of section){
 let band=[];
 for(let i=0;i<n;i++){
 let [dx,dz,s]=axes2[i],r=rad*(1+spread*(u()-.5));
 let t=lev+rad*s+(u()-.5)*slope;
 if(lev>.6)t+=.13*bevel-.105;
 band.push(vertex(dx*r,dz*r,t,ny,cl(.73+.32*t+(u()-.5)*.09,.48,1.08)));
 }
 parts.push(band);
 }
 let top=vertex((u()-.5)*.12,(u()-.5)*.13,.97+u()*.09,.995,1.09);
 function face(a,b,c){
  let aa=a[0],bb=b[0],cc=c[0];
  let ab=bb[0]-aa[0],ac=cc[0]-aa[0],db=bb[1]-aa[1],dc=cc[1]-aa[1],eb=bb[2]-aa[2],ec=cc[2]-aa[2];
  let nx=db*ec-eb*dc,ny=eb*ac-ab*ec,nz=ab*dc-db*ac,sz=(1-blend)/(sqrt(nx*nx+ny*ny+nz*nz)||1);
  nx*=sz;ny*=sz;nz*=sz;
  tri(aa,bb,cc,color,type,up);
  tune(a,len-27);tune(b,len-17);tune(c,len-7);
  function tune(v,i){
   let vv=v[1];let a=vv[0]*blend+nx,b=vv[1]*blend+ny,c=vv[2]*blend+nz,r=1/(sqrt(a*a+b*b+c*c)||1);
   buf[i]=a*r;buf[i+1]=b*r;buf[i+2]=c*r;
   buf[i+3]*=v[2];buf[i+4]*=v[2];buf[i+5]*=v[2]
  }
 }
 for(let i=0;i<n;i++){
  let j=(i+1)%n;
  for(let m=1;m<nr;m++){
   let A=parts[m-1],B=parts[m];
   if(u()>.5){face(A[i],B[i],B[j]);face(A[i],B[j],A[j])}
   else{face(A[i],B[i],A[j]);face(A[j],B[i],B[j])}
  }
  face(parts[nr-1][i],top,parts[nr-1][j]);
 }
}
function base(x,y,z,w,d,h=4){box(x,y-h*.5-.04,z,w,h,d,stone,1);box(x,y-.07,z,w+.06,.14,d+.06,tile,2);pad(x,y,z,w,d)}
function roof(x,y,z,w,d){
 box(x,y,z,w,.24,d,plaster);box(x,y+.13,z,w-.3,.05,d-.3,0x998473,3);
 for(let s of [-1,1]){box(x+s*(w/2-.08),y+.21,z,.16,.29,d,plaster);box(x,y+.21,z+s*(d/2-.08),w,.29,.16,plaster)}
}
// Hand-built furnishings in metres. Padded surfaces and rails carry smooth vertex normals.
function rvFace(a,b,c,k,m){
 tri(a[0],b[0],c[0],k,m,a[1]);
 for(let i=0;i<3;i++){buf[len-17+i]=b[1][i];buf[len-7+i]=c[1][i]}
}
function rvStrip(r,s,k,m){
 for(let j=0;j<r.length;j++){let i=(j+1)%r.length;rvFace(r[j],s[j],s[i],k,m);rvFace(r[j],s[i],r[i],k,m)}
}
function rvRail(a,b,r,k,m=4,n=6,t=r,caps=0){
 let d=unit(sub(b,a)),u=unit(cross(d,abs(d[1])<.9?up:[1,0,0])),v=cross(u,d);
 let p=[],q=[],c=rot(...d,angle);
 for(let i=0;i<n;i++){
 let h=i*TAU/n,w=plus(mul(u,cos(h)),mul(v,sin(h))),norm=rot(...w,angle);
 p.push([pt(...plus(a,mul(w,r))),norm]);q.push([pt(...plus(b,mul(w,t))),norm]);
 }
 rvStrip(p,q,k,m);
 for(let i=1;i<n-1;i++){
 if(caps&1)tri(p[0][0],p[i][0],p[i+1][0],k,m,mul(c,-1));
 if(caps&2)tri(q[0][0],q[i+1][0],q[i][0],k,m,c)
 }
}
// Mattress perimeter, inner crown, eased seam and moulded corners. Tilt along the long axis.
function rvPad(x,y,z,w,h,d,pitch,k,m=53,N=2,roll=.0,flare=.0){
 let cp=cos(pitch),sp=sin(pitch),cr=cos(roll),sr=sin(roll);
 let axis=(a,b,c)=>{let u=b*cp-c*sp;return [a*cr-u*sr,u*cr+a*sr,c*cp+b*sp]};
 let center=(a,b,c)=>pt(...plus([x,y,z],axis(a,b,c))),norm=(a,b,c)=>rot(...axis(a,b,c),angle);
 let radius=min(w*.15,d*.15,h*.51),inset=min(h*.31,radius*.84);
 let profile=N===1?[[-.44,1,-.98,.82],[-.25,0,-.4,.91],[.27,0,.37,1],[.443,1,.985,1]]:[[-.44,1,-.96,.79],[-.24,.08,-.41,.84],[.16,0,.10,.98],[.383,.32,.71,1],[.454,1,.983,1]];
 // Narrow sewn welt catches a sliver of light along the seam.
 if(N===2)profile.splice(2,1,[.126,-.045,.046,.967],[.159,0,.145,.818]);
 let ring,bot;
 for(let [py,q,ny,shade] of profile){
 let row=[],side=sqrt(1-ny*ny);
 for(let j=0;j<4;j++)for(let u=0;u<=N;u++){
 let a=(j+u/N)*PI/2,X=j===0||j===3?1:-1,Z=j<2?1:-1;
 let U=(w*.5-radius)*X+cos(a)*(radius-inset*q),V=(d*.5-radius)*Z+sin(a)*(radius-inset*q);
 let dent=flare*cos(8*V+1.6*U)*sin(2.8*U+V);
 row.push([center(U*(1+dent),h*(py+dent),V),norm(cos(a)*side,ny,sin(a)*side)])
 }
 if(ring)rvStrip(ring,row,col(k,shade),m);else bot=row;ring=row;
 }
 let top=[center(0,h*(.50+flare*.7),0),norm(0,1,0)],low=[center(0,-.47*h,0),norm(0,-1,0)];
 for(let j=0;j<ring.length;j++){let i=(j+1)%ring.length;rvFace(top,ring[i],ring[j],k,m);rvFace(low,bot[j],bot[i],col(k,.76),m)}
}
function rvSlat(x,y,z,w,h,d,k,m=4,tilt=0){
 let f=(a,b,c)=>pt(x+a*w*.5,y+(b*h*cos(tilt)-c*d*sin(tilt))*.5,z+(c*d*cos(tilt)+b*h*sin(tilt))*.5);
 let A=f(-1,-1,-1),B=f(1,-1,-1),D=f(-1,-1,1),E=f(1,-1,1),F=f(-1,1,-1),G=f(1,1,-1),H=f(-1,1,1),I=f(1,1,1);
 quad(A,F,G,B,k,m);quad(B,G,I,E,k,m);quad(E,I,H,D,k,m);quad(D,H,F,A,k,m);quad(F,H,I,G,k,m);quad(A,B,E,D,k,m)
}
function recline(x,y,z,a=0,k=cushion){
 frame(x,y,z,a,()=>{
 let upper=k===cushion,suite=k===cream,beach=k===0xe8c599,
     phase=sin(origin[0]*2.7+origin[2]*.74),tone=col(upper?0xae7056:suite?0xe1ccb6:beach?0xcaaa82:0xd9b78e,1+.04*phase),
     base=upper?0x795442:0x4a382c,h=upper?.195:.178,angleBack=.529+phase*.044;
 // A hollow box frame with inset feet, open head end, adjustable hinged slatted back and folding stays.
 for(let t of [-1,1]){
 rvSlat(.373*t,h,0,.039,upper?.132:.055,1.975,base);
 rvSlat(0,h,.961*t,.716,upper?.132:.055,.044,base);
 for(let u of [-1,1])rvRail([t*.344,.003,u*.798],[t*.344,h,u*.798],.024,base,4,6,.032);
 rvRail([.324*t,h,-.795],[.324*t,.468,-.636],.011,0x635444,0,5);
 rvRail([.324*t,h,-.795],[.324*t,h,-.395],.011,0x635444,0,5);
 rvRail([.388*t,h+.091,-.311],[.406*t,h+.091,-.311],.019,0xc0a37a,0,8,.019,2);
 }
 let top=h+(upper?.077:.042),u=cos(angleBack),v=sin(angleBack);
 rvSlat(0,top-.026,.332,.722,.047,1.277,0x664a37);
 for(let j=-2;j<=2;j++)rvSlat(j*.158,top+v*.367-.019,-.311-u*.367,.089,.036,.736,base,4,angleBack);
 rvSlat(0,top+v*.696-.032,-.311-u*.696,.727,.03,.044,base,4,angleBack);
 rvSlat(0,top+.011,-.311,.78,.053,.049,base,4,angleBack);
 rvPad(0,top+.091,.336,.761,.19,1.282,0,tone,53,2,0,.009);
 rvPad(0,top+.094*u+v*.374,-.311+.094*v-u*.374,.761,.192,.761,angleBack,tone,53,2,0,.014);
 if(upper){
 // Folded towels follow the rounded foot of the pool mattresses.
 frame(.023*phase,top+.19,.735,.056*phase,()=>{
 let stoneGrey=phase<.45?0x887e73:0xb8a897;
 rvPad(0,.002,0,.678,.025,.355,.026,stoneGrey,53,1);
 rvPad(-.012,.025,-.02,.656,.024,.319,.026,col(stoneGrey,1.1),53,1);
 for(let j=0;j<2;j++)rvSlat(0,.035+j*.001,-.137+j*.011,.598,.004,.004,0xe8dfce,53)
 })
 }
 // Tiny plaster drums between pairs on the upper terrace, clay stems on the private decks.
 if((upper&&Math.round((z+16.3)/1.28)%2===0)||(suite&&a===0&&(x< -3 || abs(x+2.2585)<.2))||(suite&&a!==0&&(x<-4||x>-2&&x< -1))){
 let dx=upper?.64:a===0?.53:.675,dy=upper?.45:.56,dz=upper?.185:-.583;
 let terr=upper?0xd4bea1:0x9c5037;
 rvRail([dx,0,dz],[dx,dy-.044,dz],upper?.171:.087,terr,0,12,upper?.132:.058,0);
 rvRail([dx,dy-.044,dz],[dx,dy,dz],upper?.149:.212,terr,0,14,upper?.161:.207,3);
 if(!upper){rvRail([dx,dy,dz],[dx,dy+.094,dz],.03,0xb7b5a7,5,8,.032,2)}
 }
 })
}
function screen(x,y,z,w,h,a=0){
 // Slim anodised frames outside the shallow photographic inset. Both faces get a sill rebate.
 let back=(a===0&&z<-.5);
 frame(x,y,z,a+(back?PI:0),()=>{
 let n=ceil(w/1.82),bronze=0x49382f,trim=0x8c7967;
 rvSlat(0,h/2,0,w,h,.08,glass,5);
 for(let yy of [.032,h-.032]){
 rvSlat(0,yy,0,w+.047,.064,.163,bronze,4);
 quad(pt(-w/2,yy-.009,.082),pt(w/2,yy-.009,.082),pt(w/2,yy+.003,.082),pt(-w/2,yy+.003,.082),trim)
 }
 for(let i=0;i<=n;i++){
 let q=w*(i/n-.5);
 rvSlat(q,h/2,0,.057,h,.157,bronze,4);
 quad(pt(q-.023,.06,.079),pt(q-.015,.06,.079),pt(q-.015,h-.06,.079),pt(q-.023,h-.06,.079),trim);
 if(i===floor(n/2)){
 for(let v of [.889,1.174])rvSlat(q,v,.105,.016,.018,.062,trim,0);
 rvRail([q,.866,.132],[q,1.197,.132],.012,0xaf9270,0,7,.012,3);
 rvSlat(q+.034,h*.5,.033,.02,h-.115,.079,0x30271f)
 }
 }
 })
}
function parasol(x,y,z,r){
 frame(x,y,z,0,()=>{
 let high=r<1.50,panels=high?4:8,flaps=high?9:6,center=high?-1.08:0,R=high?1.66:r;
 let pole=0x59412e,tone=high?0xac704e:0xb69b77,cap=high?2.54:2.81,edge=high?2.37:2.36;
 // The hotel terrace uses offset square sunshades. The lower pool uses centre-post canopies.
 if(high){
 rvSlat(.15,.071,0,.62,.142,.61,0x443930,0);
 rvRail([.15,.12,0],[.39,2.77,0],.052,pole,4,10,.045,2);
 rvRail([.38,cap-.04,0],[center,cap-.04,0],.039,pole,4,8);
 rvRail([.385,2.732,0],[center,cap,0],.005,0x524536,0,5);
 rvRail([.18,.13,0],[.2,.26,0],.062,0xaf9070,0,10,.062,2)
 }else{
 rvRail([0,.001,0],[0,.075,0],.225,0x685748,0,14,.203,2);
 rvRail([0,.075,0],[0,cap,0],.038,pole,4,10,.03);
 rvRail([0,2.13,0],[0,2.27,0],.06,0x997355,0,10,.054,3)
 }
 rvRail([center,cap-.063,0],[center,cap+.055,0],.09,pole,4,12,.061,2);
 rvRail([center,cap+.055,0],[center,cap+.104,0],.061,0xb79566,0,12,.024,2);
 for(let i=0;i<panels;i++){
 let va=(i+.5)*TAU/panels,vb=(i+1.5)*TAU/panels;
 function point(u,v,drop=0,push=0){
  let a=R*mix(cos(va),cos(vb),u),b=R*mix(sin(va),sin(vb),u),side=v+push;
  return [center+side*a,mix(cap,edge,v)-v*.041*sin(u*PI)-.033*sin(v*PI)-drop,side*b];
 }
 let hub=pt(center,cap,0),fabric=col(tone,.965+.025*cos(i*3.1));
 rvRail([center,cap-.052,0],point(0,1,.012),.013,pole,4,5);
 if(!high)rvRail([0,2.19,0],point(0,.58,.019),.009,pole,4,5);
 if(high)rvRail([center,cap-.041,0],point(.5,1,.016),.012,pole,4,5);
 for(let j=0;j<flaps;j++){
 let a=j/flaps,b=(j+1)/flaps;
 let P=(u,v,d=0,s=0)=>pt(...point(mix(a,b,u),v,d,s));
 tri(hub,P(0,.46),P(1,.46),fabric,53);
 quad(P(0,.46),P(1,.46),P(1,1),P(0,1),fabric,53);
 let fringe=(u,d)=>P(u,1,d,.012*sin((i*flaps+j)*2.1)*d*5);
 let tassel=[fringe(.0,.0),fringe(.03,.175),fringe(.14,.213),fringe(.5,.223),fringe(.86,.213),fringe(.97,.175),fringe(1,.0)];
 let stitch=[fringe(.04,.0),fringe(.07,.17),fringe(.17,.205),fringe(.5,.214),fringe(.83,.205),fringe(.93,.17),fringe(.96,.0)];
 for(let q=1;q<7;q++)quad(tassel[q-1],tassel[q],stitch[q],stitch[q-1],0xe8dbc4,53);
 for(let q=1;q<6;q++)tri(stitch[0],stitch[q],stitch[q+1],col(tone,.83+.056*cos(4.5*j+i)),53)
 }
 }
 })
}
// Rounded limestone dining slab and two dressed plinths, after the suite terrace photographs.
function rvSuiteTable(x,z){
 frame(x,0,z,PI/2,()=>{
 function rvPlinth(px,y,w,h,d,r,k,n){
  let row,bot;
  for(let [offset,height,ny] of [[.013,0,-.8],[.001,.012,0],[.001,h-.012,0],[.013,h,.8]]){
   let ring=[],side=sqrt(1-ny*ny);
   for(let j=0;j<4;j++)for(let u=0;u<=n;u++){
    let phi=(j+u/n)*PI/2,X=j===0||j===3?1:-1,Z=j<2?1:-1;
    let U=(w*.5-r)*X+cos(phi)*(r-offset),V=(d*.5-r)*Z+sin(phi)*(r-offset);
    ring.push([pt(px+U,y+height,V),rot(cos(phi)*side,ny,sin(phi)*side,angle)])
   }
   if(row)rvStrip(row,ring,k,0);else bot=ring;row=ring
  }
  for(let j=1;j<row.length-1;j++){
   tri(row[0][0],row[j+1][0],row[j][0],k,0,up);
   tri(bot[0][0],bot[j][0],bot[j+1][0],col(k,.86),0,[0,-1,0])
  }
 }
 for(let s of [-1,1]){
  rvPlinth(s*.598,.021,.359,.668,.636,.109,0xcfb48e,2);
  rvSlat(s*.598,.013,0,.305,.026,.566,0x806248,0);
  frame(s*.542,0,.791,PI+(.045*s),()=>{
   seat(0,0,0,wood);
   for(let t of [-1,1]){
    rvRail([.195*t,.42,.18],[.218*t,.631,.201],.018,0x77523e);
    rvRail([.205*t,.665,-.192],[.218*t,.631,.201],.021,0x77523e,4,6,.019,2)
   }
  })
 }
 rvPlinth(0,.685,2.104,.078,.846,.31,0xdfc9a6,5)
 })
}
function bench(x,z,a){
 frame(x,0,z,a,()=>{
 let suite=abs(z-1.55)<.01,walnut=0x553928,shell=suite?0xa98c75:0xdbcab5;
 for(let s of [-1,1]){
 for(let t of [-1,1])rvRail([.94*s,0,.323*t],[.914*s,.283,.304*t],.023,walnut,4,6,.034);
 rvSlat(.919*s,.237,0,.055,.086,.687,walnut);
 rvSlat(0,.237,.316*s,1.94,.085,.054,walnut)
 }
 rvSlat(0,.271,0,1.92,.024,.623,0x513928);
 rvSlat(0,.464,-.361,1.91,.431,.031,walnut);
 rvPad(0,.366,0,1.988,.192,.741,0,shell,53,2,0,.012);
 for(let j=0;j<3;j++)rvPad((j-1)*.65,.659,-.209+.009*j,.662,.176,.452,1.29+.027*sin(j+z),col(shell,1.08+.05*cos(2.4*j)),53,2,.03*cos(j*2.7),.033);
 if(!suite){
 rvPad(.706,.651,-.028,.393,.134,.422,1.23,0xb26b52,53,2,-.18,.04);
 rvPad(-.694,.629,-.013,.44,.155,.39,1.16,0xbe9776,54,2,.23,.053);
 }else{
 // Ceramic cups, bottle, wood tray and linen on the suite table.
 frame(-.05,.763,1.24,.13,()=>{
 rvRail([0,0,0],[0,.024,0],.219,0x835135,4,16,.224,2);
 rvRail([0,.024,0],[0,.031,0],.204,0xae7750,4,16,.205,2);
 for(let s of [-1,1]){
 let a=s*.103;
 rvRail([a,.031,-.072],[a,.109,-.072],.028,0xcdab85,0,9,.044,2);
 rvRail([a,.109,-.072],[a,.1105,-.072],.038,0x614032,0,9,.038,2)
 }
 rvRail([.02,.031,.067],[.02,.192,.067],.043,0x466957,5,10,.042);
 rvRail([.02,.192,.067],[.02,.222,.067],.042,0x466957,5,10,.017);
 rvRail([.02,.222,.067],[.02,.308,.067],.017,0x344636,5,9,.015,2);
 rvRail([.02,.296,.067],[.02,.316,.067],.018,0xc0ad8e,0,9,.018,2);
 rvSlat(.286,.008,-.021,.091,.012,.233,0xebe0c9,53)
 })
 }
 })
}
function seat(x,z,a,k=wood){
 frame(x,0,z,a,()=>{
 let dark=k===beam,cafe=k===wood,frameK=dark?0x443025:cafe?0x62462d:col(k,.86);
 let skin=dark?0x965237:cafe?0xb68963:0xd9b680;
 // Splayed feet, turned uprights, mortised rails and shadow line beneath the upholstered pad.
 for(let s of [-1,1]){
 rvRail([s*.207,0,.203],[s*.191,.448,.181],.0128,frameK,4,6,.019,2);
 rvRail([s*.205,0,-.196],[s*.196,.854,-.187],.015,frameK,4,6,.018,2);
 rvRail([s*.196,.208,-.192],[s*.196,.208,.194],.011,frameK,4,5);
 rvRail([-.199,s<0?.248:.151,s*.193],[.199,s<0?.248:.151,s*.193],.011,frameK,4,5);
 }
 rvSlat(0,.423,0,.418,.061,.41,frameK,54);
 rvPad(0,.479,.008,.427,.071,.411,0,dark?0x89543c:0xedddbe,53,1);
 // Leather straps at Fílema, a curved cane panel and bent oak rails in the wedding layouts.
 let n=6;
 let p=(j,top)=>{let u=j/n*2-1;return [.197*u,(top?.841:.681)+(dark?-.008:.019)*(1-u*u),-.19-(dark?.017:.042)*(1-u*u)]};
 for(let j=0;j<n;j++){
 let p0=p(j,0),p1=p(j,1),q0=p(j+1,0),q1=p(j+1,1);
 quad(pt(...p0),pt(...q0),pt(...q1),pt(...p1),skin,dark?53:54);
 rvRail(p1,q1,dark?.007:.014,frameK,4,5);
 rvRail(p0,q0,dark?.006:.011,frameK,4,5)
 }
 if(dark){
 for(let side of [-1,1])for(let i=-5;i<=5;i++){
 let b=i*.0335,d=.2054*side;
 quad(pt(b,.395,d),pt(b+.012,.395,d),pt(b+.012,.451,d),pt(b,.451,d),0xa48b72,54)
 }
 }
 })
}
function poolstrip(fn,n,deep=3){let last;
 for(let j=0;j<=n;j++){let [x,z,u,v]=fn(j/n),a=pt(x,.089,z),b=pt(u,.089,v),c=pt(x,-deep,z),d=pt(u,-deep,v);
 if(last){let [p,q,r,s]=last;quad(a,p,q,b,0x398d92,6);quad(a,c,r,p,stone,1);quad(b,d,s,q,stone,1)}
 last=[a,b,c,d]}
}
function winding(points,w,color=tile,curb=false){
 let p=points.map(a=>pt(...a)),edge=[],l=0;
 for(let j=0;j<p.length;j++){
 let a=p[max(0,j-1)],b=p[min(p.length-1,j+1)],v=unit([b[2]-a[2],0,a[0]-b[0]]),cen=p[j],e=[plus(cen,mul(v,w/2)),sub(cen,mul(v,w/2))];
 if(j){let v0=p[j-1];paths.push([v0,cen,w/2]);quad(edge[0],e[0],e[1],edge[1],color,2);
 for(let k=0;k<2;k++){let a=edge[k],b=e[k];quad(a,b,sub(b,[0,3.8,0]),sub(a,[0,3.8,0]),stone,1);
 if(curb){line(a,b,.095,sand,5);if(k==0&&curb===2){line(a,plus(a,[0,.89,0]),.024,iron,5);line(plus(a,[0,.89,0]),plus(b,[0,.89,0]),.033,wood,5)}}}
 }
 edge=e}
}
function smoothRoute(arr,div=6){let o=[];for(let i=0;i<arr.length-1;i++){let a=arr[max(0,i-1)],b=arr[i],c=arr[i+1],d=arr[min(arr.length-1,i+2)];
 for(let j=0;j<div;j++){let t=j/div;o.push(b.map((v,k)=>v+.5*t*(c[k]-a[k]+t*(2*a[k]-5*v+4*c[k]-d[k]+t*(-a[k]+3*v-3*c[k]+d[k])))))}}
 return o.concat([arr[arr.length-1]])}
const H=25, hotelA=.25,hotel=(x,z,h=0)=>plus([3,H,0],rot(x,h,z,hotelA)),chap=[-46,9.3,21],bio=[-79,3.2,53],ca=-1.05,chapel=(x,z,h=0)=>plus(chap,rot(x,h,z,ca));
const walkDown=[hotel(-5,-14),hotel(-6.2,-19),hotel(-12.2,-19.7),[-17,24.78,-13.21],[-33,23,-7],[-46,21,-4],[-54,19,0],[-55,18,4],[-50,17,7],[-37,15.2,6],[-25,13,6],[-19,11.8,9],[-21,11,13],[-29,10.1,15],[-38,9.68,13],[-46,9.45,13.2],[-51.6,9.32,15.8],chapel(-6.42,8.35),chapel(-5.3,9.67),chapel(-3,9.67),chapel(0,9.67)];
const covePath=[chapel(0,9.67),chapel(0,11.55),[-59.2,7.57,31.5],[-61.9,5.63,35.6],[-68,4.7,38],[-76.2,4.16,40.5],[-84.4,3.62,45.1],[-88.8,3.2,50.7],[-88.8,3.2,52.4]];
const beachWalk=[[-89.49,3.2,54.45],[-90.18,3.14,55.55],[-93,2.77,57.52],[-97.45,2.0,57.85],[-100.2,1.39,59.22],[-104.5,1.16,60.1]];
const wildPath=[[-21,11.05,13],[-14,10.8,20],[-13,10.3,31],[-16,9,38],[-24,8.1,41],[-29,7.2,45],[-28,6.3,51],[-27,5.9,54],[-34,5.4,55],[-45,4.4,53],[-49,3.71,45],[-57,3.73,44],[-67,3.2,46],[-70.55,3.2,46.21]];
const tents=[[-9,12.5,22,-1.34],[-5,12,34,-1.35],[-2,11.1,46,-1.4],[-7,10,58,-1.55],[-15,9.1,69,-1.97],[-24,8.8,28,-1.11],[-29,7.8,36,-1.13],[-18,7.1,47,-1.55],[-24,6.6,64,-1.88],[-43,5.9,40,-1.03],[-42,5.1,61,-1.9],[-38,5.7,73,-1.93]];
const rooms=[[-22,25,-58,-3.39],[-14,25,-60,-3.28],[-6,25,-60,-3.24],[2,25,-59,-3.08],[10,25,-57,-3.03],[18,25,-54,-2.99],[26,25,-51,-2.91],[35.45,25,-47,-2.79],[-34,25,-39,-1.76],[-34,25,-28,-1.8],[-34,25,-17,-1.82]];
const villa=[-35,25,-53,-2.16];
// Distinct paint colours for limestone, plaster, oak, and brown anodized metal.
const archLime=0xd6c2a5,archOx=0x594334,archMetal=0x362d27,archMortar=0xab9980;
function archLathe(x,y,z,profile,color,n=18,m=0){
 let last;
 for(let [r,h,k=color,mat=m] of profile){
  let b=[];
  for(let i=0;i<n;i++)b.push(pt(x+r*sin(i*TAU/n),y+h,z+r*cos(i*TAU/n)));
  if(last)for(let i=0;i<n;i++){let j=(i+1)%n;quad(last[i],last[j],b[j],b[i],k,mat)}
  last=b
 }
}
function archShade(x,y,z,w,d,spacing=.93){
 // Woven reed roof carried by slender oak joists. Front fascia hides the ends.
 let m=ceil(w/spacing);
 box(x,y+.068,z,w,.071,d,0xc89662,54);
 for(let j=0;j<=m;j++)box(x+(j/m-.5)*(w-.083),y-.033,z,.082,.135,d+.017,j===0||j===m?beam:archOx,4);
 for(let i of [-1,1]){
  box(x,y-.025,z+i*d/2,w+.044,.195,.122,0x76513b,4);
  box(x,y+.068,z+i*(d/2+.065),w+.046,.022,.028,archMetal)
 }
 // Light-catching ridges on the underside also read in directional light.
 let rows=ceil(d/.045);
 for(let j=0;j<rows;j++){
  let t=z-d/2+(j+.5)*d/rows,Y=y+.033;
  let a=pt(x-w/2,Y,t-.021),b=pt(x+w/2,Y,t-.021),c=pt(x+w/2,Y-.008,t),e=pt(x-w/2,Y-.008,t);
  quad(a,b,c,e,col(0xc39669,.91+.065*cos(j*94.2)),54);
  quad(e,c,pt(x+w/2,Y,t+.021),pt(x-w/2,Y,t+.021),0xcda377,54)
 }
}
function archDoor(x,z,y=0){
 // Door panel with dropped threshold, warm timber jambs, tiny dark lever and card reader.
 frame(x,y,z,0,()=>{
  box(0,1.175,.032,1.042,2.35,.082,0x34251c);
  for(let s of [-1,1]){
   box(s*.487,1.16,.11,.053,2.319,.093,0x755339,4);
   box(s*.282,1.186,.097,.022,2.02,.022,0x5c3a27,4)
  }
  box(0,2.321,.11,.94,.062,.093,wood,4);
  box(0,1.153,.076,.906,2.234,.049,0x72482f,4);
  for(let h of [.194,1.183,2.186])box(0,h,.103,.58,.02,.012,0x62402c,4);
  box(-.381,1.132,.125,.061,.233,.044,archMetal);
  box(-.381,1.183,.149,.032,.011,.008,0x8caa95);
  box(-.378,1.05,.158,.025,.024,.073,iron);
  box(-.312,1.05,.202,.145,.024,.027,archOx);
  box(0,.026,.13,1.04,.052,.281,archLime);
  box(-.711,1.461,.048,.161,.161,.105,archOx);
  box(-.711,2.191,.062,.064,.13,.122,archMetal);
  box(-.711,2.122,.086,.051,.011,.067,cream,9)
 })
}
function archShutter(x,y,z,h=1.97,w=.57){
 box(x,y,z,w+.077,h+.088,.062,archOx);
 box(x,y,z+.035,w,h,.031,0x272f2c,5);
 for(let j=0;j<8;j++)box(x+w*(j/7-.5),y-.08,z+.101,.02,h-.14,.065,j%2?0xa26841:wood,4);
 for(let j=0;j<7;j++)box(x,y-.08+(j/6-.5)*(h-.158),z+.069,w+.05,.023,.09,wood,4);
 box(x,y-.5*h-.032,z+.075,w+.111,.048,.167,archLime)
}
function archCoping(points,sz,c,m=0){
 // Section swept through the tangents of the pool curve. Each course has its own joints.
 let last,rings=[];
 for(let i=0;i<points.length;i++){
  let p=points[i],a=points[max(0,i-1)],b=points[min(points.length-1,i+1)],dx=b[0]-a[0],dz=b[1]-a[1],d=hypot(dx,dz)||1;
  let curr=sz.map(([r,y])=>pt(p[0]+r*dz/d,y,p[1]-r*dx/d));
  if(last)for(let j=0;j<curr.length-1;j++){
   let k=col(c,.98+.029*cos(i*23.4));
   quad(last[j],curr[j],curr[j+1],last[j+1],k,m)
  }
  rings.push(curr);last=curr
 }
 return rings
}
function suite(w,i){
 let f=w/2;base(0,0,0,w,14.4,5);block(0,-3.48,w,7.2);roof(0,3.21,-3.7,w,7.35);
 box(0,1.57,-3.64,w-.18,3.14,6.98,plaster);
 screen(0,0,-.108,w-.57,3.03);
 box(0,1.515,-.055,w-.59,2.961,.009,0xb7af98,20+i);
 archShade(0,3.134,1.485,w-.51,3.09,1.12);
 for(let s of [-1,1]){
  let x=s*(f-.14);
  block(x,3.48,.28,7.2);box(x,1.73,1.75,.28,3.46,3.95,stone,1);
  box(x,1.769,-3.694,.276,3.54,7.158,stone,1);
  for(let side of [-.14,.14])quad(pt(x+side,.003,3.72),pt(x+side,3.46,3.72),pt(x+side,.78,7.2),pt(x+side,0,7.2),stone,1);
  let P=(u,a,h)=>pt(x+u,3.46-a*2.68+h,3.72+a*3.48);
  for(let j=0;j<10;j++){
   let a=j/10,b=(j+1)/10,c=col(0xbfa17e,.91+.1*sin(j*77+s));
   quad(P(-.155,a,.044),P(-.155,b,.044),P(.155,b,.044),P(.155,a,.044),c);
   for(let side of [-.155,.155])quad(P(side,a,.044),P(side,b,.044),P(side,b,-.028),P(side,a,-.028),c);
   quad(P(-.155,a,0),P(-.155,a,.044),P(.155,a,.044),P(.155,a,0),archMortar)
  }
  quad(P(-.14,1,.04),P(.14,1,.04),P(.14,1,-.78),P(-.14,1,-.78),stone,1);
  box(x,3.477,1.755,.313,.051,3.935,archMortar);
  box(x,3.56,-3.685,.303,.056,7.19,archMortar)
 }
 let cx=f-1.42;
 box(cx,.022,4.02,2.32,.08,6.35,0x3e8586,6);block(cx,4,2.3,6.23);
 box(cx-1.206,.024,4.012,.154,.107,6.4,archLime,2);
 box(cx,.024,.817,2.295,.111,.149,archLime,2);
 box(cx,.026,7.175,2.273,.069,.076,0x65655a);
 for(let t=0;t<2;t++)recline(-f+1.04+t*1.06,0,5.58,0,cream);
 bench(-f+.78,1.55,PI/2);rvSuiteTable(-f+2.02,1.6);

 frame(0,0,-7.13,PI,()=>{
  archDoor(.13,0);archShutter(-1.655,1.304,.027);
  if(w>7)archShutter(2.952,1.304,.027);
 });
 pot(1.33,0,-7.12)
}
function archVillaRoom(){
 // Open lower gallery. The paired oak beams, lounge, pendant and dining area are based on the interior photo.
 box(0,1.58,-6.387,16.6,3.16,3.626,plaster);
 box(0,3.127,-2.116,16.6,.128,4.812,0xe8cda9,18);
 box(0,.019,-2.119,16.27,.048,4.694,0xc0ad94,2);
 for(let v of [-1,1]){
  box(v*8.112,1.545,-2.195,.375,3.089,4.849,v<0?stone:plaster,v<0?1:0);
  screen(v*6.582,.031,.24,2.658,3.008);
  box(0,v===1?2.994:.062,.236,15.842,.105,.148,archOx,4);
  // Panels slide in pairs, an open central passage between shaded rooms.
  box(5.187*v,1.511,.249,.077,2.935,.134,archMetal);
  box(5.107*v,1.502,.241,.036,.362,.084,0xaf9270)
 }
 for(let j=0;j<10;j++)for(let v of [-1,1])box(-7.363+j*1.623+v*.061,3.036,-2.174,.083,.162,4.743,0x684b35,4);
 box(0,1.509,-2.958,.347,3.018,3.45,0xc9ae8b);
 archDoor(-.91,-4.579,.031);archDoor(1.041,-4.579,.031);
 for(let x of [-4.502,4.502]){
  // Drapes caught at the jambs.
  frame(x<0?-5.34:5.34,.04,.113,PI/2,()=>{
   for(let j=0;j<32;j++){
    let p=(t,u)=>pt(.069*sin(t*33.719+u),u*2.941,(x<0?-1:1)*(.539*t+.13*abs(u-.419)));
    quad(p(j/32,.0),p((j+1)/32,0),p((j+1)/32,1),p(j/32,1),0xe5ccab,53)
   }
  })
 }
 let x=3.429,z=-2.139;
 archLathe(x,.043,z,[[.274,0],[.212,.1],[.204,.581],[.292,.661],[.492,.694]],0x684227,24,4);
 cyl(x,.721,z,.813,.07,0x785138,32,4);
 for(let j=0;j<4;j++){
  let a=TAU*j/4+.347;
  seat(x+1.037*sin(a),z+1.037*cos(a),a+PI)
 }
 archLathe(x,.79,z,[[.076,0],[.117,.063],[.136,.174],[.097,.213],[.077,.255],[.062,.255]],0x754836,18,49);
 // Flattened woven pendant and warm globe.
 line([x,3.071,z],[x,2.184,z],.011,archMetal,6);
 archLathe(x,1.946,z,[[.571,0],[.574,.021],[.255,.093],[.128,.162],[.06,.233],[.055,.287]],0xc29d75,32,54);
 cyl(x,1.936,z,.07,.131,cream,14,9);
 let mx=-3.606,mz=-2.49;
 box(mx,.066,mz,3.46,.052,2.861,0xb99770,54);
 bench(mx,-3.501,0);bench(-5.264,-2.318,PI/2);
 cyl(mx,.094,mz,.225,.346,0x6e4534,22,4,.171);
 cyl(mx,.426,mz,.538,.062,0x8e654d,29,4);
 box(mx,1.922,-4.514,1.733,.994,.126,archMetal);
 box(mx,1.922,-4.447,1.668,.908,.021,0x272423,5);
 for(let i=0;i<5;i++)box(3.256+i*.535,1.541,-4.472,.489,2.966,.211,col(0x916141,.84+.086*sin(i*1.96)),4);
 box(4.363,.481,-4.182,2.888,.882,.555,0x7d5236,4);box(4.363,.937,-4.183,2.906,.077,.583,archLime);
}
function makeVilla(){
 base(0,0,-.9,16.9,14.6,5);block(0,-3.9,16.9,8.6);
 archVillaRoom();
 roof(0,3.2,-4,16.85,8.5);box(-3.66,4.98,-3.8,8,3.35,8.5,plaster);roof(-3.66,6.69,-3.8,8.18,8.7);screen(-3.66,3.43,.492,7.25,2.99);
 archShade(-3.66,6.47,1.345,7.68,1.805,1);
 archShade(.32,3.226,1.643,15.923,2.95,1.11);
 // Full height side blade on the glazed corner and an offset terrace to the first floor.
 box(.123,3.356,1.432,.397,6.71,2.492,plaster);
 box(-3.698,3.25,1.192,7.903,.262,2.167,0x79604c,4);
 box(7.98,1.636,1.53,.81,3.28,4.18,stone,1);
 box(-7.93,2.38,-.88,.614,4.854,7.971,stone,1);
 frame(.366,3.4,-3.75,PI/2,()=>{
  for(let z of [-3.35,-.67,-.16,.34])archShutter(z,1.579,0,2.284,.34)
 });
 frame(0,0,-8.197,PI,()=>{
  archDoor(1.36,0);for(let z of [-5.66,-4.88,-4.1,-.39,4.33,5.1,5.88])archShutter(z,1.434,.027);
  for(let z of [1.745,3.174,4.641,5.984])archShutter(z,4.792,-.152,2.327,.411)
 });
 for(let i=0;i<4;i++)recline(-4.3+i*1.35,0,4.28,.04,cream);
 let rim=t=>{let x=(t-.5)*16,p=2.3*(1-(x/8)**2);return [x,6.125,x,6.7+p]};
 poolstrip(rim,64,4);
 archCoping(Array.from({length:65},(_,i)=>rim(i/64).slice(2)),[[.03,.062],[-.103,.064],[-.124,.043],[-.124,-.204],[.022,-.204]],0x625e51);
 box(0,.031,6.054,16.264,.156,.238,archLime,2);
 // Keep scrub below the infinity lip and the two private end decks.
 pad(0,0,7.85,13.8,.5);
 block(0,7.85,16.3,3.32);bench(4,1.75,0);pot(6.48,0,2)
}
function tent(i){
 let w=i<5?6.6:7.3,d=i<5?6.1:6.84,deck=i<5?80/7.9:100/8.6;
 let hw=w*.5,hd=d*.5,fz=hd-.35,dz=1+deck/2,rw=hw+.565;
 pad(0,0,1,w+1.3,deck);box(0,-.125,1,w+1.3,.25,deck,0x684732,4);block(0,-.32,w,d);
 // Planks have a narrow dark expansion gap, mitred edge trim and bolted framing.
 for(let j=0;j<20;j++){
  let b=fz+(dz-fz)*j/20,e=fz+(dz-fz)*(j+1)/20-.008;
  quad(pt(-rw,.009,b),pt(-rw,.009,e),pt(rw,.009,e),pt(rw,.009,b),col(0x94684c,.99+.064*cos(j*51.7+i)),4)
 }
 box(0,-.038,dz,2*rw+.174,.103,.071,0x74533a,4);
 for(let s of [-1,1]){
  box(s*rw,-.306,1,.142,.246,deck-.145,archMetal);
  box(0,-.31,1+s*(deck/2-.133),rw*2,.23,.133,archMetal);
  for(let j of [-1,1])box(s*(hw+.24),-2.6,1+j*(hd+1.23),.24,5.12,.24,archOx);
 }
 box(0,1.477,-.35,w,2.954,d,0x926a47,4);
 screen(-hw-.025,.05,-.3,d-.22,2.58,-PI/2);screen(0,.05,-hd-.36,w-.24,2.57);
 screen(0,.05,hd-.29,w-.24,2.57);screen(hw+.025,.05,-.3,d-.22,2.58,PI/2);
 box(0,1.344,hd-.238,w-.26,2.51,.01,0x89715e,32+i);
 // Ribbed oak lintel and a triangular shaded opening below the sail. Opposing corners are tensioned.
 box(0,2.853,fz+.055,w+.043,.433,.12,0xa8805e,4);
 let ribs=ceil(w/.062);
 for(let j=0;j<ribs;j++){
  let x=w*(j/ribs-.5);
  quad(pt(x,2.65,fz+.116),pt(x+.015,2.65,fz+.127),pt(x+.015,3.06,fz+.127),pt(x,3.06,fz+.116),0x6a4830,4)
 }
 for(let s of [-1,1]){
  box(s*hw,1.524,fz+.035,.126,3.077,.127,0x77523c,4);
  line([0,4.232,fz+.085],[s*hw,3.035,fz+.085],.064,archOx,6,4);
  tri(pt(0,4.106,fz-.047),pt(s*hw,2.99,fz-.047),pt(0,2.881,fz-.047),0x493729,4)
 }
 let roofPt=(u,v)=>{
  let edge=abs(u),end=v*v,fold=.009*sin(u*57+v*4)+.007*cos(v*67+u*3);
  return [u*(hw+.872+.56*end),4.161+.386*end-1.566*edge+.247*u*u+.192*edge*end+fold,
          v*(hd+.854+.5*u*u)-.35]
 };
 let n=20,m=14,col0=col(0xd19b72,.99+.046*sin(i*25.55));
 for(let j=0;j<n;j++)for(let l=0;l<m;l++){
  let u=2*j/n-1,v=2*l/m-1,x=u+2/n,y=v+2/m;
  quad(pt(...roofPt(u,v)),pt(...roofPt(u,y)),pt(...roofPt(x,y)),pt(...roofPt(x,v)),col0,7)
 }
 for(let s of [-1,1]){
  // Reinforced hem. Piping follows the edge without faceting at a distance.
  for(let k=0;k<2;k++){
   let edge=a=>k?roofPt(a,s):roofPt(s,a),num=k?n:m;
   for(let j=0;j<num;j++){
    let p=edge(2*j/num-1),q=edge(2*(j+1)/num-1);
    quad(pt(...p),pt(...q),pt(...plus(q,[0,-.037,0])),pt(...plus(p,[0,-.037,0])),0xa37a59,53)
   }
  }
  for(let v of [-1,1]){
   let top=roofPt(s,v),foot=[s*(hw+.312),-.177,.82+v*(hd+.826)];
   line(foot,top,.061,archMetal,8);
   line(plus(top,[0,.089,0]),plus(top,[0,-.072,0]),.039,0x756955,6);
   line([s*rw,.164,v*(hd-.74)],top,.011,archOx,4)
  }
  for(let j=0;j<=4;j++)box(s*rw,.457,dz-j*(dz-hd+1.05)/4,.042,.973,.036,archMetal);
  let length=dz-hd+1.05;
  for(let k=1;k<=5;k++)box(s*rw,k*.16,dz-length/2,.014,.013,length,archMetal);
  box(s*rw,.959,dz-length/2,.059,.047,length+.032,wood,4)
 }
 for(let j=-2;j<=2;j++)box(j*rw/3,.465,dz,.036,.949,.033,archMetal);
 for(let k=1;k<=5;k++)box(0,k*.16,dz,2*rw,.013,.014,archMetal);
 box(0,.96,dz,2*rw,.052,.061,wood,4);
 for(let j=0;j<2;j++)recline(-1.68+j*.99,0,hd+1.19,0,0xe5bc94);
 let px=1.55,pz=hd+1.17;
 box(px,.29,pz,2.12,.58,1.84,beam,4);box(px,.584,pz,1.9,.025,1.62,0x659295,6);block(px,pz,2.12,1.84);
 for(let s of [-1,1]){
  box(px+s*1.034,.582,pz,.199,.092,2.021,wood,4);
  box(px,.582,pz+s*.889,1.86,.092,.243,wood,4);
  for(let j=0;j<4;j++)box(px+s*1.057,.106+j*.118,pz,.03,.109,1.84,0x8c5c37,4);
 }
 for(let j=0;j<4;j++)box(px,.106+j*.118,pz+.919,2.142,.109,.045,0x8c5c37,4)
}
function archWineWall(){
 // Pocket doors and horizontal dark glass bottles, set in a built-in timber rack.
 frame(2.862,0,17.316,PI,()=>{
  box(0,3.019,.096,4.52,.498,.19,0xe3c4a4);
  box(0,2.966,.206,4.214,.035,.038,archMetal);
  for(let u of [-2.129,0,2.09]){
   box(u,1.399,.082,.201,2.812,.204,plaster);
   box(u,1.385,.191,.179,2.756,.047,archLime);
  }
  for(let j=0;j<2;j++){
   let x=-1.945+(j+.50)*.913;
   box(x,1.335,.081,.896,2.651,.144,0x714b31,4);
   for(let s of [-1,1]){
    box(x+s*.432,1.333,.161,.032,2.654,.041,beam,4);
    box(x,1.338+s*1.293,.165,.894,.071,.047,beam,4);
    box(-1.029+s*.093,1.173,.25,.036,.392,.033,archOx);
    box(-1.029+s*.093,1.034,.201,.031,.035,.124,archMetal)
   }
  }
  let cx=1.023;
  box(cx,1.398,.028,1.796,2.703,.041,0x442f20,4);
  for(let s of [-1,1])box(cx+.868*s,1.397,.182,.049,2.722,.352,beam,4);
  for(let j=0;j<=6;j++){
   let h=.081+j*.438;
   box(cx,h,.202,1.744,.044,.354,0x775032,4);
   if(j===6)break;
   for(let l=0;l<6;l++){
    if((l+2*j)%11===0)continue;
    let x=cx+(l-2.5)*.257,y=h+.077;
    // Racks hold pairs with the necks pointing away. Labels wrap the bottle barrels.
    for(let i=0;i<2;i++){
     let X=x+.097*i-.049,k=(3*l+j)%7?0x323022:0x553320;
     line([X,y,.054],[X,y,.163],.017,k,7,0,.026);
     line([X,y,.149],[X,y,.32],.045,k,8);
     line([X,y,.192],[X,y,.262],.0465,(l+j+i)%3?0xe1ceb4:0xad8460,8)
    }
   }
  }
 })
}
function archFan(x,z){
 cyl(x,3.349,z,.079,.258,archMetal,10);
 archLathe(x,3.266,z,[[.045,0],[.122,.048],[.113,.113],[.059,.126]],archOx,16);
 for(let i=0;i<3;i++)frame(x,3.319,z,.336+i*TAU/3,()=>{
  let a=pt(.094,-.008,-.038),b=pt(.094,.012,.038),c=pt(.958,.022,.111),d=pt(1.02,-.029,-.028),e=pt(1.023,-.003,.064);
  quad(a,b,c,d,0x77523a,4);tri(c,d,e,0x79563b,4)
 })
}
function archCurtain(x,z,s){
 // Fluted textile gathered at a tie halfway down.
 for(let i=0;i<28;i++){
  let strip=(u,t)=>{
   let a=t*.5+.5,w=.241+.308*abs(t);
   return pt(x+.077*sin(u*39.4)+.083*(1-a),.026+3.41*a,z+s*(w*u+.095*cos(t*PI*.5)))
  };
  let u=i/28;
  for(let j=0;j<6;j++){
   let v=j/3-1;
   quad(strip(u,v),strip(u+1/28,v),strip(u+1/28,v+1/3),strip(u,v+1/3),0xe2cbae,53)
  }
 }
 box(x+.047,1.725,z+.213*s,.235,.047,.269,0x795435,4)
}
function archWall(z,start,end,y0,y1,tone=stone,m=1){
 if(end-start>.025&&y1-y0>.02)box((start+end)/2,(y0+y1)/2,z,end-start,y1-y0,.451,tone,m)
}
function archOpening(z,x,w,base=1.008,top=2.977){
 archWall(z,x-w/2,x+w/2,0,base);archWall(z,x-w/2,x+w/2,top,3.743);
 for(let j of [-1,1]){
  box(x+j*(w/2-.032),(base+top)/2,z,.067,top-base,.129,archMetal);
  box(x,(j===1?top:base),z,w,.071,.129,archOx);
 }
 box(x,base+.008,z,w+.071,.046,.53,archLime)
}
function archRoom(s){
 let z=s*9.85,wall0=s*2.15,wall1=s*17.55;
 roof(2.42,3.83,z,11.38,15.92);
 // Service corridor carries the stucco elevation to the arrival forecourt. Deep reveals behind tall slits.
 box(6.383,1.875,z,1.898,3.76,15.87,plaster);
 box(7.651,.479,z,.639,.97,15.87,0xcbab88);
 box(7.651,3.196,z,.639,1.132,15.87,0xcbab88);
 let stops=[4.88,6.237,9.599,10.96,12.319,15.72],prev=1.915;
 for(let u of stops.concat(18.065)){
  let b=u-.279;box(7.651,1.797,s*(prev+b)/2,.639,1.668,b-prev,0xcbab88);
  if(u<17){
   box(7.675,1.796,s*u,.063,1.665,.558,0x343936,5);
   for(let j of [-1,1]){
    box(7.701,1.794,s*u+j*.255,.081,1.665,.044,archOx);
    box(7.702,1.794+j*.797,s*u,.083,.061,.551,archOx)
   }
   box(7.848,.962,s*u,.313,.048,.591,archLime)
  }
  prev=u+.279
 }
 block(6.7,z,2.52,15.9);
 // A triplet of windows like the ones photographed looking across the lounge.
 prev=-3.263;
 for(let u of [-2.167,-.769,.629]){
  archWall(wall0,prev,u-.327,0,3.743);archOpening(wall0,u,.654);
  prev=u+.327
 }
 archWall(wall0,prev,1.91,0,3.743);archWall(wall0,1.91,4.35,3.074,3.743,plaster,0);
 archWall(wall0,4.35,7.991,0,3.743);
 for(let x of [1.945,4.316])box(x,1.531,wall0,.089,3.084,.51,archOx,4);
 box(3.127,3.065,wall0,2.419,.107,.495,archOx,4);
 block(-.636,wall0,5.178,.451);block(6.17,wall0,3.642,.451);
 if(s<0){
  archWall(wall1,-3.263,-2.548,0,3.743);archOpening(wall1,-1.514,2.068,.392,3.185);
  archWall(wall1,-.48,7.992,0,3.743)
 }else{
  archWall(wall1,-3.263,-2.991,0,3.743);archOpening(wall1,-1.458,3.066,.106,3.241);
  archWall(wall1,.075,7.992,0,3.743,plaster,0);
  box(-1.548,1.691,wall1,.072,3.139,.119,archOx);
  archWineWall();
  let original=seed;
  botJar(-.423,0,16.33,1.39,false,0x897359);
  botOlive(-.423,.782,16.33,.724,true);
  seed=original;
 }
 block(2.42,wall1,11.356,.451);
 box(1.087,3.654,z,8.749,.08,14.932,0xecd4b4,18);
 box(-3.281,3.63,z,.312,.365,15.805,archOx,4);
 box(-3.477,3.623,z,.11,.286,15.79,0x6a4833,4);
 box(-3.519,3.476,z,.061,.022,15.797,archMetal);
 box(-3.175,.017,z,.152,.036,14.92,archOx);
 for(let u of [-.045,.045])box(-3.175+u,.04,z,.011,.014,14.92,0xb19879);
 for(let j=0;j<=8;j++){
  let a=z-7.401+1.85*j;
  box(-3.16,1.758,a,.119,3.493,.069,archMetal);
  box(-3.238,1.759,a,.044,3.457,.052,0x674832);
  box(-3.153,.208,a,.166,.345,.093,archOx);
  for(let t of [-1,1])box(1.123,3.545,a+t*.065,8.611,.142,.077,0x61442d,4);
  if(j<8){
   if(j===0||j===7){
    // Partial glazing at the two ends of the fully opened wall.
    box(-3.129,1.741,a+.925,.013,3.373,1.802,0x667474,5);
    box(-3.171,3.385,a+.925,.322,.115,1.811,archOx,4)
   }
   for(let x of [-.61,3.022]){
    if(j%2===0){
     cyl(x,3.581,a+.932,.117,.037,archMetal,14);
     cyl(x,3.574,a+.932,.081,.013,0xc4b296,12)
    }else{
     cyl(x,3.51,a,.04,.078,archMetal,9);
     cyl(x,3.504,a,.031,.011,cream,8,9)
    }
   }
  }
 }
 for(let u of [-1,1])archCurtain(-2.906,z+u*7.26,-u);
 archFan(.96,z+.925);
 // Whitewashed ceiling perimeter, clear shadow reveal above wood skirting.
 box(5.387,3.405,z,.126,.42,14.889,0xdfc2a2);
 box(5.31,3.206,z,.065,.028,14.885,archOx);
 box(5.386,.079,z,.106,.157,14.892,0x9a6f52,4)
}
function archBar(){
 let z=-9.85;
 box(3.21,.56,z,1.1,1.12,8.3,0x513729,4);
 for(let j=0;j<88;j++){
  let u=z-4.064+j*.09352;
  box(2.647,.565,u,.072,.939,.067,col(0x926649,.92+.087*sin(j*234)),4)
 }
 box(2.585,.106,z,.093,.119,8.31,archOx);
 box(3.21,1.068,z,1.281,.109,8.42,archOx,4);
 box(3.21,1.14,z,1.34,.1,8.55,sand);block(3.21,z,1.14,8.55);
 box(2.612,1.01,z,.049,.026,8.222,cream,9);
 line([2.426,.259,z-4.02],[2.426,.259,z+4.02],.029,0x987750,8);
 for(let j=-3;j<=3;j++)line([2.401,.259,z+j*1.243],[2.692,.259,z+j*1.243],.022,archOx,6);
 box(5.38,2,z,.104,2.48,6.1,wood,14);
 box(5.134,.475,z,.573,.949,6.25,archOx,4);
 box(5.081,.946,z,.738,.06,6.34,archLime);
 for(let s of [-1,1])box(5.187,2.075,z+s*3.104,.528,2.38,.13,archOx,4);
 for(let j=0;j<4;j++){
  let h=1.025+j*.724;
  box(5.139,h,z,.408,.051,6.116,archOx,4);
  if(j>0)box(5.014,h-.031,z,.039,.018,6.071,cream,9);
  if(j===3)continue;
  // Offset groups of real glass bottles stand forward of the backbar image.
  for(let l=0;l<15;l++){
   let z1=z+(l-7)*.365+.087*sin(l*35+j),r=.037+.012*cos(l*3.17+j),v=h+.031,b=.23+.079*cos(l*13+j*3);
   let k=[0x49543c,0x363020,0xa46b3a,0x513c29,0x686e58][(l+3*j)%5];
   archLathe(5.038,v,z1,[[r,0],[r,b*.32],[r,b*.81,l%3?0xe0cda0:0x9f6252],[r,b],[.018,b+.053],[.016,b+.128],[.017,b+.153,archOx]],k,7)
  }
 }
 for(let j=-2;j<=2;j++){
  let u=z+j*1.684;
  line([3.181,3.574,u],[3.181,2.381,u],.011,archMetal,6);
  archLathe(3.181,2.017,u,[[.173,0],[.177,.022],[.093,.146],[.062,.273],[.047,.36]],0xc79059,16,54);
  cyl(3.181,2.018,u,.082,.036,cream,12,9)
 }
}
function hotelWing(){
 base(-3,0,0,22,36,8);base(-3,0,-18.5,17,5,4);
 archRoom(-1);archRoom(1);
 archBar();pot(-2.2,0,-4,1.6)
}
function loungeSeats(){let z=-9.85;
 for(let i=0;i<6;i++){cyl(2.25,0,z-3+i*1.18,.05,.79,iron);cyl(2.25,.78,z-3+i*1.18,.25,.11,cushion,12)}
 bench(-1,-12,PI/2);bench(-1,-8,PI/2)
 }
function archNameplate(){
 // Fine brass letters stand proud of the left gate leaf. Local x increases towards negative z.
 let glyph={T:[[0,1,1,1],[.5,1,.5,0]],H:[[0,1,0,0],[1,1,1,0],[0,.5,1,.5]],
 E:[[1,1,0,1,0,0,1,0],[0,.5,.75,.5]],
 R:[[0,0,0,1,.74,1,1,.84,1,.62,.74,.5,0,.5],[.55,.5,1,0]],
 V:[[0,1,.5,0,1,1]],Y:[[0,1,.5,.55,1,1],[.5,.55,.5,0]]};
 frame(8.746,1.535,1.58,PI/2,()=>{
  [...'THE REVERY'].forEach((letter,j)=>{
   for(let path of glyph[letter]||[])for(let n=0;n<path.length-2;n+=2){
    let u=(j-4.5)*.075,p=i=>[u+(path[i]-.5)*.055,.109*path[i+1],0];
    line(p(n),p(n+2),.0068,0xf5dfbd,4)
   }
  })
 })
}
function archArrival(){
 // Stone cheeks, double bronze fins and real open pivot leaves at the entrance.
 box(9.854,-.37,0,4.12,.732,6.212,0xc0ad90,2);
 for(let s of [-1,1]){
  let tip=s>0?12.215:10.355;
  box((tip+7.61)/2,1.394,s*3.351,tip-7.61,5.152,.493,stone,1);
  box(8.663,2.006,s*1.578,.148,3.999,.951,0x936047,55);
  box(8.65,2.005,s*2.661,.121,4.0,.868,0x8c5c43,55);
  quad(pt(8.582,.013,s*1.104),pt(8.582,.013,s*2.053),pt(8.582,3.61,s*2.053),pt(8.582,3.61,s*1.104),0x93542d,16);
  block(8.65,s*2.1,.198,2.048);
  box(8.123,1.743,s*1.012,1.119,3.436,.088,0x694331,55);
  for(let n=0;n<11;n++)box(7.633+n*.1,1.743,.966*s,.09,3.339,.024,0x8b6246,4);
  box(7.613,1.316,s*.899,.035,.772,.049,0xb78a5a);
  for(let h of [.961,1.671])box(7.616,h,s*.942,.039,.037,.089,archOx);
  box(2.567,3.523,s*1.892,11.876,.231,.128,archOx,4);
  box(5.374,.012,s*1.531,6.177,.034,.741,0x7d6852,3);
  box(5.359,.026,s*1.139,6.225,.046,.054,archLime);
  for(let j=0;j<6;j++){
   let x=2.754+j*.866,z=s*1.716;
   box(x,.545,z,.142,1.092,.131,0x7d4931,55);
   box(x,1.067,z,.151,.079,.139,archOx);
   box(x,1.196,z,.12,.207,.116,0xdda674,53);
   box(x,1.109,z,.125,.027,.123,cream,9)
  }
  // Individually set stones in the two gravel strips.
  for(let j=0;j<196;j++){
   let x=2.302+6.01*abs(sin(j*2.4132+s)),z=s*(1.498+.273*sin(j*77.2)),r=.018+.044*abs(cos(j*109)),y=.024;
   let a=pt(x-r,y,z-.31*r),b=pt(x+.62*r,y,z-r),c=pt(x+r,y,z+.178*r),d=pt(x-.48*r,y,z+r),e=pt(x+.24*r,y+r*.73,z+.14*r),k=col(0xb7a189,.9+.19*cos(j*94.33));
   tri(e,a,b,k);tri(e,b,c,k);tri(e,c,d,k);tri(e,d,a,k)
  }
  archLathe(7.934,.003,s*1.489,[[.115,0],[.177,.072],[.326,.372],[.306,.581],[.26,.675],[.161,.741],[.141,.759],[.146,.799],[.111,.799],[.11,.755,archOx],[.003,.683,archMetal]],0xb08359,24,49)
 }
 for(let i=0;i<24;i++){
  let x=-3.307+i*.502;
  box(x,3.594,0,.089,.222,3.716,0xb89371,4);
  box(x+.049,3.596,0,.014,.225,3.717,0x8d6743,4)
 }
 box(8.438,3.599,0,.206,.238,5.712,archOx,4);
 archNameplate();
 if(typeof botJar==='function'&&typeof botRestore==='function'){
  let prev=seed;
  botJar(9.27,0,-2.56,1.75,true,0xcac1b2);botJar(9.03,0,-1.62,1.44,true,0xb6ab99);botRestore(prev,480)
 }else{pot(9.27,0,-2.56,1.41);pot(9.03,0,-1.62,1.16)}
}
function archLadder(x,z,a){
 frame(x,0,z,a,()=>{
  let chrome=0xb9b4a3;
  for(let v of [-1,1]){
   let u=v*.302;
   cyl(u,.065,-.246,.073,.049,0x857a65,14);
   cyl(u,.107,-.246,.049,.037,chrome,12);
   line([u,.116,-.246],[u,.68,-.246],.024,chrome,8);
   line([u,.68,.279],[u,-.09,.279],.024,chrome,8);
   for(let i=0;i<14;i++){
    let p=t=>[u,.68+.2625*sin(PI*t),.0165-.2625*cos(PI*t)];
    line(p(i/14),p((i+1)/14),.024,chrome,8)
   }
  }
 })
}
function terrace(){
 archArrival();
 let rim=t=>-13.6+1.6*cos(6.55*t-.35)+1.2*t;
 let pool=t=>{let z=mix(-17.8,17.8,t),u=pow(max(0,sin(PI*t)),.44);return [rim(t)-.6*u,z,rim(t)+3.78*u,z]};
 // Keep the reflecting plane at 25.089 m, with an inset darker infinity lip at the cliff edge.
 const n=144;
 poolstrip(pool,n,7.8);
 let p=Array.from({length:n+1},(_,i)=>pool(i/n)),sea=p.map(v=>v.slice(0,2)),deck=p.map(v=>v.slice(2));
 archCoping(sea,[[-.128,-.203],[-.128,.052],[-.109,.078],[.018,.081],[.022,.028]],0x625e54);
 archCoping(deck,[[-.028,.02],[-.028,.093],[-.011,.108],[.281,.108],[.311,.088],[.313,-.02]],0xd7c3a9,2);
 // A short curved stone return and light limestone coping at the end of the sunbed row.
 let left=sea.slice(0,17);
 archCoping(left,[[-.38,-.132],[-.38,.624],[-.058,.624],[-.058,-.12]],stone,1);
 archCoping(left,[[-.403,.601],[-.403,.666],[-.385,.689],[-.044,.689],[-.027,.666],[-.027,.598]],archLime);
 for(let j of [16,126]){
  let [x,z]=deck[j],q=deck[j-1],r=deck[j+1];
  archLadder(x,z,-PI/2-atan2(r[0]-q[0],r[1]-q[1]))
 }
 for(let j=0;j<35;j++){let t=(j+.5)/35,z=t*35.6-17.8,u=sin(PI*t)**.44;block(rim(t)+1.58*u,z,4.32*u,1.04)}
 loungers=len;for(let i=0;i<6;i++){recline(-7.74,-.01,-16.3+i*1.28,-PI/2);if(!(i%2))parasol(-6.72,0,-15.7+i*1.28,1.42)}
 planters=len;potsStart=gauss.length;for(let z of [-8,-5,4,8,13]){pot(-3.69,0,z,1.18)}
 potsEnd=gauss.length;cafeNorth=len;for(let z of [-9,-14]){cyl(-6.12,0,z,.1,.61,beam);cyl(-6.12,.6,z,.47,.062,plaster,14);seat(-6.12,z+.72,PI);seat(-6.12,z-.72,0);if(z===5||z===-9)aperitivo(-6.12,.663,z,z*.18)}

 cafeNorthEnd=len;
 // Slim limestone shelves clear the planned eastern seat row.
 for(let i=0;i<4;i++){
  let z=3.78+i*3.59;
  box(5.32,.654,z,.148,1.31,1.204,wood,4);
  box(5.267,1.327,z,.321,.079,1.264,archLime);
  pot(5.277,1.362,z,.469)
 }
}
function cafeSeats(){
 for(let z of [-5,15,10,5]){cyl(-6.12,0,z,.1,.61,beam);cyl(-6.12,.6,z,.47,.062,plaster,14);seat(-6.12,z+.72,PI);seat(-6.12,z-.72,0);if(z===5||z===-9)aperitivo(-6.12,.663,z,z*.18)}
}
function archNiche(x,y,w,h,top){
 // Hand-cut limestone opening. The back is dark, the lower lip reflects sunlight.
 box(x,y,-.066,w+.071,h+.083,.035,0x342b1e);
 box(x,y-h/2+.011,.042,w+.068,.047,.271,0x9f8465);
 for(let v of [-1,1])box(x+v*(w/2+.011),y,.042,.059,h+.043,.244,0x83684f);
 box(x,y+h/2,.055,w+.109,top?.052:.041,.258,0x8c745b);
}
function makeChapel(){
 base(0,0,4.3,10.1,12.7,4.3);
 box(0,.083,.14,5.21,.166,2.3,tile,2);
 for(let j=0;j<21;j++){
  let x=(j-10)*.248;
  box(x,.159,1.173,.245,.052,.281,col(archLime,.942+.076*cos(j*371)))
 }
 block(0,-1.92,4.2,4.02);
 // Set the entrance into the actual thickness of the walls.
 for(let s of [-1,1]){
  box(s*1.374,1.475,-2.131,1.5,2.888,4.243,0x987c60,12);
  box(s*.805,1.406,-.048,.119,2.336,.327,0x735c47);
  for(let i=0;i<8;i++){
   let x=s*(.694+.003*sin(i*8+s)),y=.326+.294*i;
   box(x,y,-.031,.221+.019*cos(i*63+s),.291,.524+.011*sin(i*27+s),col(0xaf9982,.93+.065*sin(i*33+s)));
   box(x,y+.146,.168,.204,.009,.058,0x705945)
  }
  box(s*.557,1.381,-.246,.102,2.376,.197,0x493227,4);
  box(s*.501,1.371,-.288,.057,2.333,.023,0x835738,4);
  box(s*4.97,.25,3.54,.21,.56,9.11,stone,1);
  for(let j=0;j<20;j++)box(s*4.97,.556,-.783+.455*j,.282,.076,.449,col(archLime,.93+.067*sin(j*77+s)))
 }
 box(0,1.456,-1.422,1.291,2.565,.152,0x201a12);
 box(0,1.389,-.752,1.086,2.417,.181,0x271e16,4);
 for(let i=0;i<11;i++)box((i-5)*.094,1.361,-.646,.091,2.364,.057,col(0x34271b,.93+.093*cos(i*53)),4);
 box(0,1.393,-.592,.035,2.371,.077,0x3c2b21,4);
 for(let v of [-1,1])box(v*.072,1.275,-.582,.031,.172,.074,0x8f6d43);
 box(0,2.642,-.033,1.784,.217,.527,0xa18b71);
 box(0,2.746,.038,1.856,.047,.447,0xb19c80);
 box(0,.193,.037,1.447,.066,.758,0xc0ad92);
 box(0,2.832,-2.131,1.31,.179,4.243,0xb29877,12);
 // Barrel vault with pitched outer courses. Fitted slate strips follow both the crown and the spring.
 let profile=(t,z,r=0)=>{
  let x=2.161*sin(t),y=2.799+1.452*cos(t),n=unit([sin(t)/2.161,cos(t)/1.452,0]);
  return pt(x+n[0]*r,y+n[1]*r,z)
 };
 let n=48;
 for(let j=0;j<n;j++){
  let a=PI*(j/n-.5),b=PI*((j+1)/n-.5),p=profile(a,-.009),q=profile(b,-.009);
  tri(p,q,pt(0,2.819,-.009),0xb29877,12);
  tri(profile(b,-4.257),profile(a,-4.257),pt(0,2.819,-4.257),stone,1);
  quad(p,q,profile(b,-4.25),profile(a,-4.25),stone,1);
  let u=profile(a,.097,.012),v=profile(b,.097,.012),w=profile(b,.097,-.143),l=profile(a,.097,-.143);
  quad(u,v,w,l,col(0x92745a,.95+.033*sin(j*29)));
  quad(l,w,profile(b,-.017,-.143),profile(a,-.017,-.143),0x6a523e);
  // Slate laps shed towards the spring. The exposed front pieces vary gently in colour and depth.
  let lo=j<n/2?a:b,hi=j<n/2?b:a;
  for(let t=0;t<10;t++){
   let z=.151+.01*cos(j*15+t*23)-.444*t,e=z-.454,y=.066+.011*cos(23*j+57*t);
   let k=col(0xaf9b7f,.928+.081*sin(j*13+t));
   let A=profile(lo,z,y),B=profile(hi,z,.043),C=profile(hi,e,.043),D=profile(lo,e,y);
   quad(A,B,C,D,k);quad(A,D,profile(lo,e,-.007),profile(lo,z,-.007),0x7d6852);
   if(t===0)quad(A,B,profile(hi,z,-.007),profile(lo,z,-.007),k)
  }
 }
 archNiche(0,3.06,.347,.372,false);archNiche(0,3.514,.308,.342,true);
 // Unadorned cream stone cross set into a squat carved pedestal.
 box(0,4.304,-.012,.253,.107,.232,archLime);
 box(0,4.607,-.008,.082,.688,.102,0xf0e3cb);
 box(0,4.722,-.008,.519,.084,.112,0xf0e3cb);
 for(let s of [-1,1]){
 for(let i=0;i<24;i++){let a=rr(2.5,4.56),h=rr(.55,3.61);rock(a*s,h-1.42,rr(-3.25,.5),.91,rr(1.43,3.18),1.4,pick([0x776754,0x857359,0x665549]))}
 for(let i=0;i<11;i++)bush(s*rr(2.32,4.85),rr(2.85,4.4),rr(-3.14,-.27),rr(.42,1.28),0x637039,35)}
 for(let j=0;j<12;j++){rock(rr(-3.2,3.2),3.8,-4.32,2.04,rr(1.46,3.62),2.2,0x8c755c);bush(rr(-2.8,2.8),4.6,-2.85,1.64,0x5d6a44,55)}
}
function lace(a,b,h,w){
 // Gather each span at the anchor points and let the folds deepen under their own weight.
 // Keep the gathered ends just clear of the exposed rock at the right tie-back.
 let pin=p=>[p[0],p[1],p[2]+(p[0]>4?.31:p[0]>3?.47:p[0]<-4?.08:0)];
 a=pin(a);b=pin(b);
 let length=hypot(...sub(b,a)),grad=cl((b[1]-a[1])/length,-.83,.83);
 let middle=a[0]<0&&b[0]>0,right=a[0]>1.31,width=w*(middle?1.18:1.75);
 let nx=max(20,ceil(length*10)),ny=34;
 function point(t,l){
  let [x,y,z]=lerp(a,b,t),s=sin(t*PI),v=4*t*(1-t),q=(l-.47)*width*(.247+s);
  let u=(l*3.764+.024*sin(l*15.32)+.098*t+.051*v*sin(l*TAU))*TAU;
  let d=(.043*sin(u)+.009*sin(u*1.973))*(.192+.808*v);
  let lift=.013*sin(l*17+2.7*t)*s+.018*l*cos(9.63*t);
  return pt(x+.784*q*grad+.012*s*cos(u+t),
            y-(h+.41*width)*v-q*(1-.18*abs(grad))+lift,
            z+.041+d+(.246+(right?.324:.124))*s+.11*l*s)
 }
 let verts=[];
 for(let i=0;i<=nx;i++){
  let t=i/nx,row=[];
  for(let j=0;j<=ny;j++){
   let l=j/ny,p=point(t,l);
   let tangent=sub(point(t+.0001,l),point(t-.0001,l)),across=sub(point(t,l+.0001),point(t,l-.0001));
   let n=unit(cross(across,tangent));
   row.push([p,n])
  }
  verts.push(row)
 }
 function fold(a,b,c,k){
  tri(a[0],b[0],c[0],k,53,a[1]);
  for(let j=0;j<3;j++){buf[len-17+j]=b[1][j];buf[len-7+j]=c[1][j]}
 }
 for(let i=0;i<nx;i++)for(let j=0;j<ny;j++){
  let r=verts[i],s=verts[i+1],k=col(0xfff7ea,.982+.018*cos(j*.74));
  fold(r[j],s[j],s[j+1],k);fold(r[j],s[j+1],r[j+1],k)
 }
}
function floral(x,y,z,r){r*=.83;
 for(let j=0;j<12;j++){let u=rr(0,TAU),l=rr(.09,1)*r,h=rr(.32,1.4)*r,X=x+l*sin(u),Z=z+l*cos(u);
 line([x,y,z],[X,y+h,Z],.006,0x74794e,3);let s=rr(.028,.056),k=[0xfffef9,0xc0d4ae,0xf5f8ff,0x82a8dc,0xf8f8ef][j%5];
 let q=pt(X,y+h+s,Z),q2=pt(X,y+h-s,Z),ring=[pt(X+s,y+h,Z),pt(X,y+h,Z+s),pt(X-s,y+h,Z),pt(X,y+h,Z-s)];
 for(let k1=0;k1<4;k1++){let t=ring[k1],v=ring[(k1+1)%4];tri(q,t,v,k);tri(q2,t,v,k)}
 if(j%2){let o=pt(x+l*.5*sin(u),y+h*.49,z+l*.5*cos(u));tri(o,pt(X+.05,y+h*.68,Z),pt(X+.11,y+h*.99,Z-.04),0x6a7645)}
 splat(X,y+h,Z,s*.74,s*.75,s*.75,k,.73)}
}
function ceremony(){
 let p=[[-4.7,.67,1.4],[-2.15,1.93,.74],[-.81,2.87,.36],[.48,2.95,.36],[1.44,4.03,.22],[3.3,2.17,.73],[4.74,.61,1.3]];
 for(let i=1;i<p.length;i++)lace(p[i-1],p[i],i===3?.22:.41,.23);
 box(0,.02,5.96,1.46,.022,9.3,0xb6b8aa,8);
 for(let s of [-1,1]){box(s*.685,.037,5.96,.053,.015,9.3,0xf3ebd7);box(s*.51,.51,.84,.062,.77,.073,wood)}
 box(0,.918,.84,1.43,.088,.68,linen);for(let i=0;i<13;i++)floral(-.69+.114*i,.94,.98,.18);
 for(let i=0;i<5;i++){
 let z=3.66+i*1.19;block(-2.17,z,2.43,.47);block(2.47,z,3.08,.47);
 for(let j=0;j<9;j++){let s=j<4?-1:1,x=s*(1.16+.654*(j<4?3-j:j-4));seat(x,z,PI,0xa4764b)}
 for(let s of [-1,1]){floral(.948*s,.046,z-.24,.24);cyl(.84*s,.04,z+.18,.08,.23,cream,8)}}
 for(let s of [-1,1]){for(let i=0;i<7;i++)floral(s*(1.1+i*.36),.058,1.58+.18*sin(i),rr(.35,.68))}
}
function supper(){
 // Three 15-place arrangements including an end seat.
 for(let i=0;i<3;i++){let x=-1.76+2.92*i,z=9.93;
 block(x,z,1.95,6.45);box(x,.754,z,.92,.065,5.84,linen);box(x,.38,z,.77,.74,5.53,0xeaddc9,7);
 for(let j=-3;j<=3;j++){
 let v=z+j*.784;for(let s of [-1,1]){
 seat(x+s*.763,v,-s*PI/2,beam);cyl(x+s*.299,.79,v,.151,.02,0xfffcf2,14);box(x+s*.29,.813,v,.182,.014,.088,0xb0836c);cyl(x+s*.197,.789,v+.21,.019,.131,0xe9c9a1,5,0,.04)}
 if(j%2===0){cyl(x,.789,v,.061,.14,stone);floral(x,.93,v,.135)}
 else{cyl(x,.789,v,.031,.33,cream);cyl(x,1.12,v,.021,.081,0xffd692,6,9,.001);splat(x,1.16,v,.072,.113,.074,0xffcf77,.59)}
 }
 seat(x,z+3.18,PI,beam)}
}
function aperitivo(x,y,z,a=0){
 frame(x,y,z,a,()=>{
 // Lightweight blown glasses, terracotta tray and orange slices.
 cyl(.047,0,-.013,.177,.012,0x964f30,28,0,.187);
 for(let i of [-1,1]){
  let x=.05+i*.07,z=.047*i;
  cyl(x,.012,z,.031,.087,0xbd6d26,12,56,.036);
  cyl(x,.099,z,.036,.006,0xf6cb83,12,56,.036);
  rvRail([x,.101,z],[x,.13,z],.036,0xe6ddce,5,14,.037);
  cyl(x,.13,z,.038,.002,0xb6aaa0,12,56);
  line([x-.018,.088,z],[x-.03,.165,z-.018],.0024,0x704126,5);
  line([x+.019,.125,z-.015],[x+.024,.125,z-.013],.027,0xeaa144,13)
 }
 frame(-.15,.011,.133,-.34,()=>{
  box(0,.002,0,.148,.004,.204,0x2a575e);
  box(0,.011,0,.142,.017,.201,0xf2e5cc);
  box(0,.022,0,.148,.003,.204,0x31535a);
  box(0,.024,-.045,.086,.002,.013,0xc3a87a);
  box(0,.024,-.024,.048,.002,.004,0xc3a87a)
 })
 })
}
function emptyVenue(){
 for(let i=0;i<3;i++)for(let j=0;j<4;j++){
  let x=-1.74+i*2.9,z=4.63+j*3.58;
  frame(x,0,z,0,()=>{
   box(0,.724,0,.89,.074,1.24,wood,4);
   box(0,.77,0,.912,.023,1.257,0xdfc9a6,57);
   box(0,.36,0,.25,.72,.4,beam);
   for(let s of [-1,1]){
    seat(.73*s,0,-s*PI/2,beam);
    frame(.241*s,.783,0,s*PI/2,()=>{
     box(0,.001,0,.428,.003,.455,0xe5d6be,54);
     let h=.17+(i%2)*.035;
     let side=.215;
     for(let q=0;q<12;q++){
       let a=-.212+.0353*q,st=a+.0356,b=.0031*sin(q*2.7),d=.0031*sin((q+1)*2.7);
       let u=sin(q*1.56)*.018,v=sin((q+1)*1.56)*.018;
       quad(pt(a,-.008,side),pt(st,-.008,side),pt(st,-h+v,side+d),pt(a,-h+u,side+b),0xe2ceb1,54)
     }
     cyl(0,.003,0,.113,.015,0xccc1aa,24,57,.139);
     cyl(0,.018,0,.136,.004,0xf2ecdd,24,57,.137);
     cyl(0,.022,0,.092,.012,0xe0d4bc,20,57,.105);
     rvPad(0,.043,0,.084,.025,.173,.018,0xeee7d8,53,1);
     box(0,.057,.006,.087,.003,.023,0x977149,55);
     for(let q of [-1,1]){
      box(.164*q,.007,.038,.01,.006,.13,0xc4ad85,55);
      box(.164*q,.008,-.041,q===1?.018:.012,.005,.034,0xe2d6c5,55);
      for(let f=-1;f<=1;f++)box(.164*q+.006*f,.008,-.072,q===1?.006:.003,.003,.032,0xdbceb6,55)
     }
     cyl(.19,.001,-.156,.027,.093,0xabc0b9,10,5,.035);
     cyl(.19,.093,-.156,.036,.003,0xece3d3,10,57);
     cyl(.12,.002,-.209,.027,.004,0xb7c4c6,10,5);
     cyl(.12,.006,-.209,.003,.076,0xdbddd7,6,56);
     cyl(.12,.082,-.209,.014,.032,0xc8bdb0,10,5,.037);
     rvRail([.12,.114,-.209],[.12,.172,-.209],.037,0xe4ddca,5,12,.031);
    })
   }
   let v=.365*cos((i+j)*PI);
   cyl(0, .782,v,.045,.099,0x9d7358,14,57,.058);
   cyl(0,.881,v,.058,.049,0xb99475,14,57,.025);
   cyl(0,.93,v,.025,.039,0xb08a6b,12,57);
   for(let t=0;t<5;t++){
    let a=t*2.399+j,d=.071*sin(a),u=.081*cos(a),h=.995+t*.034;
    line([0,.936,v],[d,h+.045,v+u],.0018,0x69743f,4);
    for(let o of [-1,1]){
     let p=pt(d*.7,h-.008,v+u*.71),q=pt(d*1.35+.029*o,h+.019,v+u*1.38);
     let mid=lerp(p,q,.52),k=t%2?0x727748:0x939557;
     quad(p,plus(mid,[.009,.005,-.012]),q,plus(mid,[-.01,.006,.014]),k,48)
    }
   }
  })
 }
}

function lowerPool(){
 base(0,0,0,23,12,2.16);
 poolstrip(t=>{let a=t*PI,b=cos(a),z=.5+sin(2*a)*1.12;return [b*9.5,z-2.85*sin(a),b*9.5,z+2.85*sin(a)]},88,1.2);
 const path=Array.from({length:177},(_,j)=>{let a=j*TAU/176;return [9.5*cos(a),.5+2.24*abs(sin(a))*cos(a)+2.85*sin(a)]});
 archCoping(path,[[-.024,.012],[-.024,.096],[-.013,.111],[.271,.112],[.285,.092],[.287,-.013]],0xd7c8b3);
 archCoping(path,[[.281,.042],[.303,.042],[.307,-.003]],0x907856);
 
 block(0,.67,17.45,5.32);coveChairs=len;for(let j=0;j<6;j++){recline(j*2.16-6.02,0,-4.3,0,0xe8c599);if(j%2)parasol(j*2.16-7.15,0,-4.9,1.53)}
 coveTrees=len;tree(-10.23,0,-4.88,.75);tree(9.1,0,-2.89,1.2)
}
function shoreline(z){
 const p=[[-530,-165],[-220,-92],[-138,-78],[-103,-68],[-82,-78],[-68,-104],[-45,-122],[-19,-138],[-4,-152],[3,-118],[16,-147],[27,-141],[38,-128],[48,-120],[58,-115],[63,-116],[69,-125],[77,-150],[103,-161],[130,-174],[230,-215],[380,-169],[630,-240]];
 for(let i=1;i<p.length;i++)if(z<=p[i][0])return mix(p[i-1][1],p[i][1],cl((z-p[i-1][0])/(p[i][0]-p[i-1][0])))+sin(z*.42)*3+sin(z*.81)*1.4;return -200
}
function raw(x,z){
 let d=x-shoreline(z),m=sin(x*.102+sin(z*.17))*1.15+sin(z*.156+x*.21)*.82+sin(x*1.033+sin(z*1.62))*.29+cos(z*.655)*.43;
 let valley=sm(-18,10,z-.14*x)*sm(103,64,z+.31*x)*sm(21,-7,x+.13*z);
 let hill=22+sm(-30,65,x)*5+max(0,x-45)*.34+max(0,-z-92)*.135+max(0,z-93)*.11;
 let cliff=sm(-72,-45,x+.1*z+3*sin(.067*z));
 let n=m+hill*(cliff*(1-valley)+valley*.48*sm(-76,17,x))+(1-cliff)*3.2+(1-sm(83,128,z))*sm(81,99,z)*8*sm(-55,-114,x);
 let oldTerrain=mix(-5,min(n,max(2.3+d*.57,2.2)),sm(-9,6,d))+.38*m-7*sm(130,245,abs(z))*(1-sm(0,70,d));
 let shore=cl((x+116)*.101,-4,2.7)+.09*m;
 return mix(oldTerrain,shore,sm(-132,-122,x)*sm(-84,-100,x)*sm(11,5,abs(z-59.7)))
}
const G=402,offX=209,offZ=180,ground=new Float32Array(G*G),clearance=new Float32Array(G*G).fill(1),grade=new Float32Array(G*G).fill(999);
function alt(x,z){let a=x+offX,b=z+offZ,i=floor(a),j=floor(b),k=i+j*G;if(i<0||j<0||i>=G-1||j>=G-1)return raw(x,z);return mix(mix(ground[k],ground[k+1],a-i),mix(ground[k+G],ground[k+G+1],a-i),b-j)}
function nearest(x,z,p){
 let [a,b,r]=p,dx=b[0]-a[0],dz=b[2]-a[2],f=cl(((x-a[0])*dx+(z-a[2])*dz)/(dx*dx+dz*dz||1));return [hypot(x-a[0]-dx*f,z-a[2]-dz*f)-r,mix(a[1],b[1],f)]
}
function makeLand(){
 for(let j=0;j<G;j++)for(let i=0;i<G;i++)ground[j*G+i]=raw(i-offX,j-offZ);
 function shape(cx,cz,r,fn,ispath){
 for(let x=floor(cx-r);x<=cx+r;x++)for(let z=floor(cz-r);z<=cz+r;z++){
 let k=x+offX+(z+offZ)*G,[d,h]=fn(x,z);
 if(d>5||k<0||k>=G*G)continue;
 let t=d+(ispath?-.39:0);clearance[k]=min(clearance[k],sm(.8,2.7,d));
 if(t<grade[k]){grade[k]=t;let low=h-(ispath?.63:1.26);
 ground[k]=mix(low,raw(x,z),sm(.82,5,d))}}}
 for(let p of pads)shape(p[0],p[2],hypot(p[4],p[5])+6,(x,z)=>[dist(x,z,p),p[1]],false);
 for(let p of paths)shape(p[0][0],p[0][2],hypot(...sub(p[1],p[0]))+p[2]+6,(x,z)=>nearest(x,z,p),true);
 // Distance-adaptive triangulation and a broken limestone coast.
 {
 const xs=[],zs=[];
 function knots(a,groups){let s=groups[0][0];a.push(s);for(let i=1;i<groups.length;i++){
   let [t,d]=groups[i],n=ceil((t-s)/d);for(let j=1;j<=n;j++)a.push(s+(t-s)*j/n);s=t
 }}
 knots(xs,[[-299],[-228,17],[-172,6],[-142,2.65],[-121,1.9],[-102,.88],[16,1.23],[48,2.34],[86,4.7],[210,11.4],[460,23.5],[890,47]]);
 knots(zs,[[-590],[-290,34],[-174,13],[-103,6.6],[-66,2.3],[27,1.35],[82,1.03],[108,.82],[111,1.1],[160,4.45],[260,9.7],[410,19],[684,40]]);
 function hsh(a,b){let v=Math.imul(a,1597334677)^Math.imul(b,3812015801);v=Math.imul(v^(v>>>16),2146121005);v=Math.imul(v^(v>>>15),2221713035);return ((v^(v>>>16))>>>0)/4294967296}
 function nv(a,b){let x=floor(a),z=floor(b),f=a-x,g=b-z;f*=f*(3-2*f);g*=g*(3-2*g);
 return mix(mix(hsh(x,z),hsh(x+1,z),f),mix(hsh(x,z+1),hsh(x+1,z+1),f),g)}
 function lip(x){return 95.8+sin(x*.07)*2.65+1.79*sin(.192*x)+.7*cos(.73*x)-.1*(x+97)}
 function faceHeight(x,z){
  let h=alt(x,z);
  // Preserve the hotel profile, graded ravine and water line. Build out the
  // exposed rock shelf, then shape the receding ridge beyond the access road.
  let f=sm(-151,-121,x)*sm(-13,-49,x)*sm(145,119,z);
  if(f>0&&z>75){
   let u=z-lip(x),cuts=nv(x*.91,z*.21),halo=sm(-11,1,u+1.5*sin(x*.33)),step=sm(-2.15,2.52,u+1.71*cuts);
   let crown=21.4+1.74*sin(x*.081)+3.6*nv(x*.14,z*.093)+1.49*(cuts-.5);
   h=mix(h,max(h,halo*7.7+step*(crown-7.7)),f);
  }
  let edge=max(sm(104,188,x),sm(128,217,abs(z)))*sm(-49,16,x);
  if(edge>0){
   let h0=nv(x*.0084,z*.0084),h1=nv(x*.017,z*.017),h2=nv(x*.052-.3*h1,z*.052);
   let spine=1-abs(2*h0-1),peak=sm(110,510,x);
   let m=23+max(0,x-45)*.245+max(0,abs(z)-130)*.082;
   m+=(24+34*peak)*spine+23*h1+11*h2-15+14*sin(z*.016+x*.004);
   h=mix(h,m,edge);
  }
  return h;
 }
 let X=xs.length,Z=zs.length,grid=new Array(X*Z);
 for(let j=0;j<Z;j++)for(let i=0;i<X;i++){
  let dx=min((xs[i+1]??999)-xs[i],xs[i]-(xs[i-1]??-999)),dz=min((zs[j+1]??999)-zs[j],zs[j]-(zs[j-1]??-999));
  let x=xs[i]+(hsh(i,j)-.5)*.24*dx,z=zs[j]+(hsh(j,-i)-.5)*.24*dz;
  let y=faceHeight(x,z);
  let beach=sm(-124,-114,x)*sm(-91,-103,x)*sm(9,4,abs(z-59.7));
  let g=grade[offX+Math.round(x)+(Math.round(z)+offZ)*G]??999;
  let amplitude=sm(.38,2.38,g)*mix(.088,.012,beach);
  y+=amplitude*(hsh(i*19,j*31)-.5);
  grid[j*X+i]=[x,y,z,beach];
 }
 // Use central finite differences on the displaced mesh. Normals and albedo
 // are shared between adjacent triangles to remove triangular lighting steps.
 for(let j=0;j<Z;j++)for(let i=0;i<X;i++){
  let k=j*X+i,q=grid[k],x=q[0],z=q[2],y=q[1],b=q[3];
  let L=i>0?grid[k-1]:q,R=i<X-1?grid[k+1]:q,U=j>0?grid[k-X]:q,D=j<Z-1?grid[k+X]:q;
  let sx=R[0]-L[0],sy=R[1]-L[1],sz=R[2]-L[2],tx=D[0]-U[0],ty=D[1]-U[1],tz=D[2]-U[2];
  let ax=ty*sz-tz*sy,ay=tz*sx-tx*sz,az=tx*sy-ty*sx;
  let inv=1/(sqrt(ax*ax+ay*ay+az*az)||1),ny=ay*inv;
  let ao=1-.23*cl((L[1]+R[1]+U[1]+D[1]-4*y)/(1.1*(sx+tz)));
  let green=sm(.62,.85,ny)*sm(2.,6.,y)*sm(.41,.78,.39*nv(.14*x,.14*z)+.41*nv(.043*x,.043*z)+.2*nv(.007*x,.007*z));
  let hue=nv(.071*x,.061*z),v=ao*(.86+.25*nv(.32*x,-.29*z)+.1*hue)*(1-.24*sm(.5,.04,y));
  let r=mix(mix(.51,.76,ny),.355,green),gg=mix(mix(.46,.632,ny),.358,green),bb=mix(mix(.403,.466,ny),.202,green);
  q[4]=ax*inv;q[5]=ny;q[6]=az*inv;q[7]=v*mix(r,.637,b);q[8]=v*mix(gg,.56,b);q[9]=v*mix(bb,.487,b);
 }
 function landscape(a,b,c){
  tri(a,b,c,stone,46,up);
  for(let i=0;i<3;i++){let p=i===0?a:i===1?b:c,v=len-27+i*10;
   buf[v]=p[4];buf[v+1]=p[5];buf[v+2]=p[6];buf[v+3]=p[7];buf[v+4]=p[8];buf[v+5]=p[9]}
 }
 for(let j=1;j<Z;j++)for(let i=1;i<X;i++){
  let k=j*X+i,a=grid[k-1],b=grid[k],c=grid[k-X],d=grid[k-X-1];
  if(max(a[1],b[1],c[1],d[1])<-.8)continue;
  if(abs(a[1]-c[1])>abs(b[1]-d[1])){landscape(a,b,d);landscape(b,c,d)}
  else{landscape(a,b,c);landscape(a,c,d)}
 }
 // Strata form a single cliff, with independently chipped blocks at the lip.
 let snap=seed;
 for(let i=0;i<226;i++){
  let x=rr(-132,-49),z=lip(x)+(i<164?rr(-10,-2.6):rr(1.71,3.8)),h=faceHeight(x,z),w=rr(.57,2.9);
  let rim=i>=164;
  rock(x,h-(rim?.46:.62),z,w,rim?rr(.48,1.28):rr(.81,2.52),rr(.76,2.9),col(pick([0x897561,0x726658,0x927c62,0x7d736c]),rr(.81,1.175)));
 }
 // Fine shingle follows the irregular tide line. Small rounded pebbles catch
 // grazing light and break up the contact between water and the sloping bank.
 for(let i=0;i<780;i++){
  let z=rr(54.65,64.9),x=-114.84+.82*sin(z*1.78)+rr(-.43,2.54),r=rr(.029,.092),y=alt(x,z);
  if(y<-.03)continue;
  rock(x,y-.005,z,r,r*rr(.35,.68),r*rr(.49,1.3),col(pick([0x958779,0x88786b,0x756656,0x95847c,0x564f49,0x766350,0xa79784]),rr(.69,1.06)))
 }
 seed=snap;
 }
 for(let i=0;i<4500;i++){
 let z=rr(-149,145),x=i<1550?shoreline(z)+rr(-19,35):rr(-135,65),y=alt(x,z),k=offX+Math.round(x)+(Math.round(z)+offZ)*G;
 if((x< -91&&x> -124&&abs(z-59)<7.4)||clearance[k]<.8||y<-.84&&i>=1550)continue;
 let r=i<1550?rr(.51,4.41):rr(.3,1.85);
 if(y<-.82&&r<2.8)continue;
 if(i<1550||rand()<.31||x< -82){
 if(i<1550)r*=.45;if(z>78&&x< -91)r*=.66;let h=r*rr(.47,1.33);rock(x,max(y-.28,-1.6),z,r,h,r*rr(.47,1.14),col(pick([0x847465,0xa28b77,0x847365,0xa5957d]),rr(.74,1.22)))}
 else if(y>1)bush(x,y-.22,z,r*1.08,pick([0x858349,0x73763b,0x747138,0x646c3f,0x9c884d,0x686935]),18)}
 for(let i=0;i<560;i++){
 let x=rr(-73,2),z=rr(14,79),y=alt(x,z),k=offX+Math.round(x)+(Math.round(z)+offZ)*G;
 if(clearance[k]>.46)bush(x,y-.3,z,rr(.64,2.38),pick([0x627039,0x777b44,0x485934,0x5c6836]),32)}
 for(let i=0;i<94;i++){
 let z=rr(-54,4),x=rr(-66,-52),y=alt(x,z);
 if(clearance[offX+Math.round(x)+(Math.round(z)+offZ)*G]>.86)rock(x,y-.22,z,rr(1.2,3.4),rr(1.13,3.4),rr(1.42,3.64),pick([0x89755c,0x92755a,0x776751]))}
 for(let j=0;j<155;j++){let z=rr(-109,147),x=rr(40,130)+max(0,-z*.41);tree(x,alt(x,z)-.26,z,rr(.79,1.45))}
 for(let i=0;i<110;i++){
 let x=rr(-137,-52),z=rr(91,114);rock(x,alt(x,z)-1.2,z,rr(2,7),rr(1.2,4.6),rr(3,8),col(0x8e7c68,rr(.78,1.1)))}
}
function build(){
 frame(3,H,0,hotelA,hotelWing);frame(3,H,0,hotelA,terrace);
 rooms.forEach((v,i)=>frame(...v,()=>suite(i>6?9.306:6.597,i)));frame(...villa,makeVilla);
 tents.forEach((v,i)=>frame(...v,()=>tent(i)));
 frame(...chap,ca,makeChapel);frame(...bio,.29,lowerPool);
 winding(smoothRoute(walkDown,5).slice(0,66),3.32,0xd4bf9e,2);winding(smoothRoute(walkDown,5).slice(65,-8),2.02,0xd4bf9e);winding(smoothRoute(covePath).slice(3,-4),1.87,sand,1);winding(smoothRoute(wildPath),2.07,sand,true);
 winding(smoothRoute([[-15,10.27,32],[-7,10.3,40],[-8,9.75,50],[-13,8.55,56],[-18,7.45,57],[-26,6.3,54]]),1.99,sand);
 winding(smoothRoute([[-36,5.5,54],[-33,5.1,63],[-31,5.26,70],[-28,5.35,76]]),1.9,sand);
 winding(smoothRoute([[40,26,-32],[24,25,-35],[5,25,-41],[-12,25,-44],[-22,25,-42],[-24,25,-33],[-23,25,-20],[-16,24.76,-10]]),3.13,sand);
 winding(smoothRoute([[-6,25,-14],[4,25,-21],[16,25,-23],[20,25,-10],hotel(14,0)]),3.3,tile);
 winding(smoothRoute([[14,25,-24],[35,26,-32],[47,27,-56],[68,32,-91],[74,33,-121]]),4.19,sand);
 winding(smoothRoute([hotel(8.1,0),hotel(14,0),[27,26,-2],[31,26,12],[26,25,42],[19,25,60],[10,23,93],[0,22,130]]),5.24,0xc0ad90);
 for(let i=0;i<9;i++){let z=-16+i*3.76;if(abs(z+3.72)>3.1)if(abs(z+3.06)>3.4)tree(14.98,24.3,z,.95)}
 for(let p of [[-50,9.18,16],[-40,9,25],[-39,9.4,18],[-52.51,7.42,30],[-30,8.19,42]])tree(...p,1.04);
 winding(smoothRoute(beachWalk,7),1.68,0xbca487);
 makeLand();botHabitat();
 // Small shingle area and three pairs of canvas wind shelters from the aerial.
 for(let [x,z,r,h] of [[-126,52,2.4,1.1],[-129,53.1,2.6,1.32],[-125,55,1.77,.5],[-119,56.9,.68,.24],[-113,60,.49,.21],[-119,62.76,1.17,.54],[-122,65.6,1.92,.98],[-131,67.1,2.82,1.38],[-135,64.7,1.8,.78],[-137,58.8,1.14,.44],[-124,58.86,.52,.33],[-115.55,59.42,.84,.34],[-127,63,1.04,.63]]){
 rock(x,-.078,z,r,h,r*.86,0x806f62)}
 for(let i=0;i<115;i++){
 let z=rr(54.65,65.27),x=rr(-120.73,-112.74),r=rr(.057,.447);
 if(x< -116&&r<.31)continue;
 rock(x,max(0,alt(x,z))-.04,z,r,r*.49,r*.72,pick([0x7d6853,0x867869,0xb49b82]))}
 for(let i=0;i<620;i++){let x=rr(-121,-101),z=rr(52.4,66),r=rr(.028,.168);if(x> -106&&z>58&&z<61.4)continue;rock(x,alt(x,z)-.024,z,r,r*.57,r*.86,pick([0x998474,0x775d4d,0xc0ad8e,0x72594d]))}
 for(let [x,z] of [[-102.4,55.1],[-105.8,63.85],[-109.2,55.42]]){
 frame(x,alt(x,z)+.11,z,-1.47,()=>{box(0,.01,0,1.96,.28,2.08,wood,4);box(0,.21,0,1.9,.2,2,linen);box(0,.37,-.71,1.65,.24,.46,sand);
 for(let a of [-1,1]){quad(pt(0,1.74,-.99),pt(a*1.17,.16,-.99),pt(a*1.17,.16,1.11),pt(0,1.74,1.11),plaster,7);line([0,1.76,1.11],[a*1.14,.12,1.11],.036,beam)}
 block(0,0,2.1,2.15)})}
 
 worldEnd=len;decorStart=gauss.length;
 frame(...chap,ca,ceremony);chapelDone=len;chapelCloud=gauss.length;frame(3,H,0,hotelA,supper);eventEnd=len;
 frame(3,H,0,hotelA,emptyVenue);geoEnd=len;
 frame(3,H,0,hotelA,loungeSeats);loungeEnd=len;
 frame(3,H,0,hotelA,cafeSeats);cafeEnd=len;
 quad([-3600,0,-3600],[-3600,0,3600],[3600,0,3600],[3600,0,-3600],0x156c79,10);
 buf=buf.slice(0,len);gauss=new Float32Array(gauss)
}
build();

const track=[
 ['The cove','Aerial view',[69,108,116],[-42,12,6],[130,136,146,119],'The curved infinity pool sits at the top of the cliff. A switchback leads down to the tented pavilions and a second pool near the water.'],
 ['Arrival','Upper level',hotel(17,0,1.89),hotel(-6,0,1.56),[13,62,28,29],'The open gates frame a first glimpse of the sea. Walk straight through to the pool deck.'],
 ['Infinity pool','Welcome drinks',hotel(-7.54,16.31,1.65),hotel(-6.19,7.11,1.34),[65,58,63,70,72],'A proposed welcome reception on the upper terrace, with nine standing tables. Check the narrow strip between the pool and the pots, room for trays and where guests would go in wind or rain.'],
 ['Fílema','Dinner',hotel(.01,2.89,1.65),hotel(.38,10.64,1.13),[73,137,77,10],'Three tables of 15 show a possible dinner setup in the dining room. Confirm table sizes, service space and wet-weather capacity with the hotel.'],
 ['The switchback','Down to the cove',[-49,21.95,-2.62],[-39,11.8,25],[130,88,119],'The path doubles back beneath the upper terrace. The route and slopes are estimated. Ask the venue about buggy access.'],
 ['St. Anthony’s','Ceremony',chapel(0,9.78,1.65),chapel(0,0,1.86),[9,12],'Five rows of nine face the stone chapel. The façade and drape follow the wedding photos. The terrace size and chapel location are estimates.'],
 ['Looking back','From the couple’s side',chapel(.04,1.91,1.62),chapel(.04,10.3,1.32),[9,12,61],'Turn around to see the guests and the water behind them. This is a proposed orientation. Confirm the actual sightline before planning photographs.'],
 ['The Revery Wild','Pavilions',[-61.9,7.28,35.6],[-21,9.35,48],[136,119,107,110,61],'Five cliffside and seven seafront tents sit in the sheltered cove. The lower paths and decks are approximate.'],
 ['Seafront pool','Separate from the sea',[-88.8,4.85,52.4],[-76.2,3.55,52.5],[64,128,136,129,146],'This is the lower pool. The daybeds are farther down on the shingle. Choose Sea access to see the shore or take the guided walk to the water.'],
 ['The villa','Private terrace',plus(villa.slice(0,3),rot(6.75,1.65,5.63,villa[3])),plus(villa.slice(0,3),rot(-3,1.38,1.75,villa[3])),[104,146,141,144],'The two-storey villa occupies the corner of the suite wing. Its pool follows the headland.'],
 ['Cliff suites','Private terrace',plus(rooms[9].slice(0,3),rot(-.39,1.65,.85,rooms[9][3])),plus(rooms[9].slice(0,3),rot(.39,.8,8.5,rooms[9][3])),[132,93,60,94,99],'Seven Horizon and four Signature suites are shown on the upper level. Individual room assignments and interior layouts are illustrative.'],
 ['Bar lounge','Dancing · proposed layout',hotel(-1.22,-2.71,1.65),hotel(.42,-10.51,1.34),[72,75,77,73],'The planning brief identifies the indoor lounge and bar for the after-party, with some furniture removed. This mock-up places 35 dancers on roughly 34 m² and 10 others at the edges. Confirm clear width, DJ position, sound restrictions and closing time.'],
 ['Getting ready','St. Anthony’s courtyard',chapel(-.73,10.36,1.65),chapel(.13,2.1,1.58),[9,12,136,62],'Watch guests arrive with flowers while others sit and wait. The rest of the group is at the gate, on the terrace and walking down the switchback.'],
 ['The shoreline','Sea access · approximate route',[-105,2.8,59.86],[-119,.46,59.2],[129,146,136,85,128],'The photos show a small, rocky inlet below the pool. Guests have reported swimming here and slippery rock underfoot. The last stretch is interpretive. The water entry, steps, gradients and accessibility have not been verified.'],
 ['Pool terrace','Drinks · along the deck',hotel(-8.66,-7.42,1.65),hotel(-6.7,1.07,1.24),[65,63,58,70],'A second view of the suggested drinks area, looking back towards the dining room. Compare the space occupied by groups with the clear path for circulation.'],
 ['At the bar','Dancing · reverse view',hotel(.45,-14.53,1.65),hotel(-.24,-6,1.36),[72,75,77],'Look across the dance floor from the DJ end. A bar runs along the room, leaving the edge facing the terrace open in this model. Check the real doors and available floor area with the venue.']
];
const samples=[
 [96,.265,.162,.404,.37],[85,.041,.37,.391,.216],[37,.088,.096,.691,.068],[73,.008,.822,.301,.172],
 [9,0,0,1,1],[72,.31,.294,.396,.251],[73,.027,.39,.244,.203],[62,.702,.407,.071,.29],
 [56,.251,.318,.544,.427],[134,.01,.024,.98,.917],[141,0,.033,1,.944],[137,.225,.022,.51,.086],
 [129,.135,.564,.258,.213],[37,.062,.769,.861,.091],[39,.174,.602,.187,.114],[56,.534,.859,.378,.087]];

const itinerary=[hotel(17,0,.24),hotel(8.7,0),hotel(-4.38,0),hotel(-4.83,-3.12),hotel(-4.89,-8),...walkDown,chapel(0,9.5),chapel(0,6.9),chapel(0,3.55),chapel(0,1.99),chapel(0,2.02),chapel(0,4.9),...covePath,...beachWalk,[-109.4,.734,60.1],[-112.1,.425,59.9]];
const suns=[unit([-.84,.713,.318]),unit([-.961,.307,-.46]),unit([-.97,.066,-.46])];
function axes(f){let r=unit(cross(f,up));return [...r,...cross(r,f),...f]}
function pose(eye,target){let f=unit(sub(target,eye));return {eye:eye.slice(),yaw:atan2(f[0],-f[2]),pitch:asin(f[1]),d:hypot(...sub(eye,target)),target:target.slice()}}
function facing(p){return [cos(p.pitch)*sin(p.yaw),sin(p.pitch),-cos(p.pitch)*cos(p.yaw)]}
let noise=new Uint8Array(256*256);for(let i=0;i<noise.length;i++)noise[i]=rand()*256;
let heights=Uint8Array.from(ground,v=>cl((v+10)/50)*255);
const shared=`
uniform vec3 eye, sun, vessel;
uniform vec2 bow;
uniform int afloat;
uniform mat3 cam,lightCam;
uniform vec2 lens, viewport;
uniform float time;
uniform vec3 nearOrigin;
vec3 localClip(vec3 p){return (p-nearOrigin)*lightCam/vec3(22.,22.,205.);}
uniform int light,pass,setting;
vec4 project(vec3 p){
 vec3 v=(p-eye)*cam;
 return vec4(v.xy*lens,v.z*1.000077-.326,v.z);
}
vec3 shadowClip(vec3 p){return (p-vec3(-24.,14.,5.))*lightCam/vec3(108.,108.,205.);}
`;
const meshV=shared+`
layout(location=0) in vec3 position;
layout(location=1) in vec3 normal;
layout(location=2) in vec3 color;
layout(location=3) in float kind;
out vec3 P,N,C;out vec2 leafUV;flat out int K;
void main(){
 P=position;N=normal;if(afloat==1){mat2 vesselR=mat2(bow.x,-bow.y,bow.y,bow.x); P.xz=vesselR*P.xz;N.xz=vesselR*N.xz;P+=vessel;}C=color;K=int(kind+.5);
 float code=floor(fract(kind)*128.+.5);leafUV=vec2(mod(code,8.),floor(code/8.))*.25;
 gl_Position=pass==1?vec4(shadowClip(P),1.):pass==2?vec4(localClip(P),1.):project(P);
}`;
const frag=shared+`
uniform highp sampler2D shadows, nearMap, grain, groundMap, leaves, reflectedMap;
uniform highp sampler3D skyVolume;
uniform float waterY, volumeReady;
out vec4 outColor;
float sat(float v){return clamp(v,0.,1.);}
float hash(vec2 p){vec3 a=fract(vec3(p.xyx)*vec3(.1031,.103,.0973));a+=dot(a,a.yzx+33.33);return fract((a.x+a.y)*a.z);}
float ns(vec2 uv){return texture(grain,uv/256.).r;}
float fb(vec2 uv){return ns(uv)*.55+ns(uv*2.7+14.)*.28+ns(uv*7.7+36.)*.17;}
vec3 sunTint(){return light==0?vec3(1.,.945,.862):(light==1?vec3(1.,.771,.552):vec3(1.,.499,.253));}
vec3 horizon(){return light==0?vec3(.81,.825,.811):(light==1?vec3(.99,.835,.685):vec3(.984,.575,.361));}
vec3 sky(vec3 d){
 float v=sat(d.y),s=sat(dot(d,sun));
 vec3 top=light==0?vec3(.178,.384,.546):(light==1?vec3(.211,.377,.516):vec3(.107,.161,.273));
 vec3 horiz=horizon();float power=light==2?3.5:2.52;
 vec3 col=mix(top,horiz,exp(-power*pow(v+.0001,.71)));
 if(light==2)col+=vec3(.13,.01,.095)*exp(-abs(v-.19)*7.);
 vec2 uv=vec2(d.z+.04,d.x)/(v+.084);
 float a=fb(uv*vec2(1.38,4.23)+22.2);
 float b=fb(uv*4.+fb(uv*2.6))*.45+.55*a;
 float clouds=smoothstep(.525,.757,b)*smoothstep(.004,.073,v)*(1.-smoothstep(.26,.9,v));
 col=mix(col,light==2?vec3(.44,.286,.273):mix(vec3(.84,.854,.86),horiz,.4),clouds*(light==2?.38:.31));
 col+=vec3(.038,.063,.078)*exp(-abs(v-.2)*4.)*float(light==0);
 float glow=pow(s,7.)*(light==0?.185:.27)+.206*pow(s,56.)+.32*pow(s,670.)+.42*pow(s,4000.);
 if(light>0)col+=sunTint()*.094*pow(s,2.4);
 return col+sunTint()*(glow+3.1*smoothstep(.999947,.999985,s));
}
float openLight(vec3 p,vec3 n){
 vec3 uvw=(p+n*.40+vec3(126.,2.,72.))/vec3(176.,48.,162.);
 vec3 ed=min(uvw,1.-uvw);
 return mix(1.,texture(skyVolume,uvw).r,smoothstep(0.,.04,min(ed.x,min(ed.y,ed.z)))*volumeReady);
}
float shadePCF(highp sampler2D smap,vec3 sc,float radius,float bias){
 vec2 texel=vec2(1.)/vec2(textureSize(smap,0));
 float sum=0.;
 const vec2 taps[12]=vec2[](vec2(.125,.152),vec2(-.342,.105),vec2(.192,-.387),vec2(.172,.489),vec2(-.532,-.276),vec2(.652,-.188),vec2(-.381,.612),vec2(-.13,-.768),vec2(.726,.369),vec2(-.839,.194),vec2(.501,-.787),vec2(.193,.963));
 for(int i=0;i<12;i++){
  float d=textureLod(smap,sc.xy+taps[i]*texel*radius,0.).r;
  sum+=smoothstep(-bias*.4,bias*.4,d+bias-sc.z);
 }
 return sum/12.;
}
float shadow(vec3 p,vec3 n){
 float bias=.00004+.000115*(1.-abs(dot(n,sun)));
 vec3 sc=.5+.5*localClip(p+n*.024);float r=max(abs(sc.x-.5),abs(sc.y-.5));
 float v=1.;
 if(r<.495)v=shadePCF(nearMap,sc,1.66,bias*.71);
 if(r<.44)return v;
 vec3 farPos=.5+.5*shadowClip(p+n*.076);
 float v2=1.;
 if(max(abs(farPos.x-.5),abs(farPos.y-.5))<.497)v2=shadePCF(shadows,farPos,1.29,bias*2.);
 return mix(v,v2,smoothstep(.44,.495,r));
}
vec3 tonemap(vec3 col,vec3 p){
 float dst=length(p-eye);float fog=1.-exp(-dst*(light==0?.00114:.00136));
 vec3 air=mix(horizon(),vec3(.656,.738,.783),light==2?.14:.43);
 return mix(col,air,fog);
}
vec3 sensor(vec3 x){
 // Neutral photographic shoulder fades the brightest highlights to white.
 vec3 a=max(vec3(.0),x);vec3 hi=max(a-.62,vec3(.0));
 vec3 b=min(a,vec3(.62))+hi/(1.+hi*2.16);
 return pow(b,vec3(.473));
}
vec3 radiance(vec3 base,vec3 n,vec3 p,float rough,float specular,float back){
 vec3 v=normalize(eye-p);
 float diffuse=max(0.,dot(n,sun));
 float spill=back*max(0.,dot(-n,sun));
 float visible=shadow(p,n);
 float openness=openLight(p,n);
 vec3 skyFill=light==0?vec3(.371,.456,.579):(light==1?vec3(.321,.364,.422):vec3(.131,.147,.207));
 vec3 bounce=light==0?vec3(.34,.274,.211):(light==1?vec3(.352,.23,.147):vec3(.138,.081,.061));
 vec3 fill=mix(bounce,skyFill,.54+.455*n.y);
 fill*=mix(.302,1.,openness);
 fill+=vec3(.138,.107,.079)*(1.-openness)*(light==2?.51:1.);
 vec3 warm=sunTint()*sunTint()*(light==0?1.27:(light==1?1.49:1.04));
 float NoV=clamp(dot(n,v),.001,1.);
 vec3 halfDir=normalize(v+sun);
 float NoH=max(0.,dot(n,halfDir)),NoL=max(0.,dot(n,sun));
 float a2=rough*rough*rough*rough;
 float f=NoH*NoH*(a2-1.)+1.;
 float gloss=specular*(.037+.8*pow(1.-sat(dot(v,halfDir)),5.));
 float dis=min(65.,a2/max(.00001,3.14159265*f*f));
 float k=rough*.55; float gg=1./max(.031,4.*mix(NoV,1.,k)*mix(NoL,1.,k));
 vec3 c=pow(max(vec3(.004),base),vec3(2.16))*(fill+warm*(diffuse+spill)*visible);
 c+=warm*(gloss*dis*gg*NoL*visible);
 c+=fill*specular*(.021+.155*pow(1.-NoV,4.))*(1.-.44*rough);
 return c;
}
vec3 illuminate(vec3 color,vec3 n,vec3 p){
 vec3 a=color*color;
 return tonemap(sensor(a*((light==2?.13:.32)+sunTint()*sunTint()*max(0.,dot(n,sun))*1.13*shadow(p,n))),p);
}

`;
function photoCoords(){
 return [...rooms,villa,...tents].map(([x,y,z,a],i)=>{
 let w=i<7?6.597-.59:i<11?9.306-.59:i===11?15.8:i<17?6.34:7.04;
 return 'if(k=='+(20+i)+'){row=vec4('+[x,z,cos(a),-sin(a)].map(q=>q.toFixed(7)).join(',')+');w='+w.toFixed(4)+';height='+y.toFixed(3)+';id='+(i<11?8:i===11?10:9)+';}'
 }).join('\n')
}
const meshF=frag+`
in vec3 P,N,C;in vec2 leafUV;flat in int K;
uniform highp sampler2D album;
uniform float mapped;
uniform int party;
vec3 crop(int id, vec2 st){
 vec2 uv=vec2(float(id%4),float(id/4));
 return texture(album,(uv+.006+.988*clamp(st,0.,1.))*.25).rgb;
}
vec3 tiled(int id,vec2 st){return crop(id,1.-abs(mod(st,2.)-1.));}
vec2 hotelSpace(vec2 b){return vec2(dot(b,vec2(.96891242,-.24740396)),dot(b,vec2(.24740396,.96891242)));}
vec3 wallData(int k, vec3 base,vec3 p,vec3 normal,vec2 uv) {
 vec2 b=hotelSpace(p.xz-vec2(3.,0.));float h=p.y-25.;
 if(k==12){
 vec2 delta=p.xz-vec2(-46.,21.);
 vec2 l=vec2(dot(delta,vec2(.497571,.867423)),dot(delta,vec2(-.867423,.497571)));
 vec3 c=tiled(0,uv/vec2(3.2,2.3))*.97;
 float y=p.y-9.3;
 if(l.y>-.11&&abs(l.x)<2.13&&abs(normal.y)<.2){
 vec2 st=vec2(.698+.165*l.x,.812-.104*y);
 if(st.x>.982)st.x=1.964-st.x;
 if(y>2.61&&abs(l.x)<1.02&&y<4.24)c=mix(c,crop(4,st)*1.16,(1.-smoothstep(.59,1.02,abs(l.x)))*smoothstep(2.61,2.94,y));
 else if(abs(l.x)>.79&&y>.31&&y<2.67)c=tiled(0,vec2(l.x*.3,y*.43))*.91;
 }
 return mix(base,c,.9);
 }
 if(k==14)return crop(5,vec2(.5+(b.y+9.85)/6.1,(3.24-h)/2.48))*1.36;
 if(k==15)return crop(6,vec2(.5-(b.x-2.38)/5.96,1.-h/3.7))*1.26;
 if(k==16)return crop(7,vec2((abs(b.y)-1.10)/.96,1.-h/3.62))*1.22;
 if(k>=20&&k<44){
 vec4 row=vec4(0.);
 float w=0.,height=0.;int id=8;
 ${photoCoords()}
 vec2 v=p.xz-row.xy;
 vec2 st=vec2(.5+dot(v,row.zw)/w,1.-(p.y-height)/(k<32?3.04:2.63));
 vec3 a=crop(id,st);return mix(base,a*1.36,.98);
 }
 if(k==1){
 vec2 a=uv*vec2(.272,-.394);
 a+=.023*vec2(fb(uv*.875),fb(uv*1.1+3.));
 vec3 sampleA=tiled(0,a);
 vec3 sampleB=tiled(0,a*.961+vec2(.632,.426));
 float t=smoothstep(.403,.569,fb(uv*.316));
 return mix(base,mix(sampleA,sampleB,t)*1.074,.89);}
 if(k==2){
 float closeC=length(p.xz-vec2(-46.,21.));
 if((closeC<11.5&&p.y<10.1)||(length(p.xz-vec2(-79.,53.))<13.2&&abs(p.y-3.2)<.15))return mix(base,tiled(13,uv/vec2(3.92,1.18))*.985,.76);
 if(h>-.1&&abs(b.x)<5.4&&abs(b.y)>2.1&&abs(b.y)<17.9)return mix(base,tiled(3,b/vec2(3.64,1.815))*1.515,.615);
 return mix(base,tiled(15,uv/vec2(2.612,1.1))*.94,.65);
 }
 if(k==3){
 vec2 stoneUV=vec2(uv.x+.14*uv.y,uv.y-.23*uv.x)+.33*vec2(sin(uv.y*.73),cos(uv.x*.47));
 vec3 a=tiled(1,stoneUV/vec2(10.4,4.84))*1.65;
 a=mix(a,base, .12+.72*smoothstep(22.,115.,length(p-eye)));
 if(p.y<5.4)a=tiled(12,uv/vec2(3.1,2.31))*1.58;
 if(p.x< -96.&&p.y<2.5&&abs(p.z-59.)<8.5&&normal.y>.68)a=mix(vec3(.68,.562,.47),tiled(12,uv/vec2(1.38,.83))*1.72,.59)+vec3(.39*(fb(uv*40.)-.5));
 return mix(base,a,.8);
 }
 if(k==4||k==17)return mix(base,base*(.46+1.56*tiled(2,uv/vec2(2.712,.249))),.87);
 if(k==5)return base;
 if(k==18)return tiled(11,b/vec2(3.2,1.5))*1.14;
 if(k==7)return base*(.94+.076*tiled(11,uv/vec2(1.57,.79)));
 return base;
}

vec3 water(vec3 d,bool sea,vec3 worldPos){
 vec2 uv=worldPos.xz;float t=time*.43;float dist=length(worldPos-eye);
 float isCove=1.-step(5.,worldPos.y);
 vec2 q=mat2(.91,.412,-.412,.91)*uv*(sea?.81:2.05);
 float a=fb(q*vec2(.86,3.35)+vec2(.35*t,-t));
 float b=fb(q*vec2(4.68,1.31)+vec2(-1.32*t,.45*t));
 vec2 waves=vec2(a-.5,b-.5)+.46*(vec2(fb(uv*6.+t),fb(uv*13.-t))-.5);
 float motion=sea?.42:.083;
 vec3 n=normalize(vec3(waves.x*motion,1.,waves.y*motion));
 vec3 r=reflect(d,n);float spec=clamp(dot(r,sun),0.,1.);
 float fres=.022+.978*pow(1.-sat(dot(-d,n)),4.78);
 vec3 skyColor=sky(r);vec3 c;
 if(sea){
  float depth=texture(groundMap,(worldPos.xz+vec2(209.5,180.5))/402.).r*50.-10.;
  depth=mix(depth,-9.,smoothstep(122.,178.,max(abs(uv.y-20.),abs(uv.x+9.))));
  float edge=smoothstep(-6.3,1.4,depth+1.79*(a-.52));
  c=mix(vec3(.084,.252,.324),vec3(.163,.508,.51),edge);
  c+=vec3(.037,.053,.04)*fb(uv*.12);
  float foam=smoothstep(-1.63,.93,depth+3.*(a-.42)+1.2*sin(uv.y*1.73+t))*smoothstep(.12,.79,b);
  c=mix(c,vec3(.83,.887,.835),foam);
  c*=light==2?vec3(.567,.441,.468):(light==1?vec3(.84,.786,.712):vec3(1.));
  float broad=1.-smoothstep(60.,940.,dist);
  c*=.93+.26*(b-.35)*broad;
  c=mix(c,skyColor,.06+.33*fres+.05*(a-.5));
    c=mix(c,horizon()*.87,.77*smoothstep(178.,3450.,dist));
  vec2 rel=mat2(bow.x,bow.y,-bow.y,bow.x)*(uv-vessel.xz);
  if(abs(rel.x)<42.&&rel.y<25.&&rel.y> -108.){
    float churn=1.-smoothstep(.0,7.3,abs(rel.x));
    float vWake=1.-smoothstep(.1,2.4,abs(abs(rel.x)-4.5+.22*rel.y+1.6*(a-.5)));
    float whiteWater=(churn*smoothstep(15.,25.,-rel.y)+vWake*smoothstep(-7.,6.,-rel.y))*(1.-smoothstep(21.,104.,-rel.y));
    float dark=(1.-smoothstep(4.,8.,abs(rel.x)))*(1.-smoothstep(16.,27.,abs(rel.y)));
    c=mix(c*(1.-.39*dark),vec3(.86,.95,.94),clamp(whiteWater*(a+b-.47),0.,.75));
  }
  if(waterY<.1&&eye.y>0.){
    vec2 scr=gl_FragCoord.xy/viewport+waves*vec2(.02,.07);
    vec4 mirrorColor=textureLod(reflectedMap,clamp(scr,.001,.999),.7+1.4*fres);
    c=mix(c,mirrorColor.rgb,mirrorColor.a*min(.76,.38+.7*fres));
  }

 }else{
  float poolShadow=shadow(worldPos,vec3(0.,1.,0.));
  vec2 poolLocal=mat2(.96891,.2474,-.2474,.96891)*(uv-vec2(3.,0.));
  float curveT=clamp((poolLocal.y+17.8)/35.6,0.,1.);
  float rim=-13.6+1.6*cos(6.55*curveT-.35)+1.2*curveT;
  float span=pow(max(.0001,sin(3.141593*curveT)),.44);
  float innerEdge=min(poolLocal.x-(rim-.6*span),(rim+3.78*span)-poolLocal.x);
  float rimBand=1.-smoothstep(.19,.254,innerEdge);
  rimBand*=smoothstep(-.05,.01,innerEdge)*float(abs(poolLocal.y)<17.81);
  float caustic=abs(ns(q*2.39+t*.37)-ns(q*1.91-t*.24));
  float glimmer=pow(1.-sat(caustic*3.),6.);
  c=mix(vec3(.138,.299,.348),vec3(.164,.276,.212),isCove);
  c*=.89+.31*fb(uv*1.75)+.035*glimmer+.16*(a-.5);
  vec2 tile=fract((uv+waves*.076)*5.35);
  c+=vec3(.013,.029,.026)*max(smoothstep(.962,.992,tile.x),smoothstep(.962,.992,tile.y))*(1.-smoothstep(2.,11.,dist));
  c=mix(c,c*vec3(.48,.62,.68),rimBand);
  c*=mix(.48,1.,poolShadow)*(light==2?vec3(.389,.433,.543):(light==1?vec3(.854,.853,.793):vec3(1.)));
  vec2 tex=gl_FragCoord.xy/viewport;
  tex+=vec2(.009,.026)*waves*(.86+.25*fres);
  vec4 mir=textureLod(reflectedMap,clamp(tex,.001,.999),.25+.95*fres);
  float present=1.-smoothstep(.13,.32,abs(waterY-worldPos.y));
  vec3 reflected=mix(skyColor,mir.rgb+skyColor*(1.-mir.a),present);
  c=mix(c,reflected,clamp(.157+.828*fres+.115*isCove,.14,.95));
  c+=vec3(.014,.033,.026)*glimmer*(1.-fres)*poolShadow*(light==2?.15:1.);
 }
 vec3 glare=sunTint()*(.082*pow(spec,29.)+.28*pow(spec,311.)+2.6*pow(spec,1945.));
 return c+glare*(sea?1.:shadow(worldPos,vec3(0.,1.,0.)));
}
vec3 textile(vec3 p,float gr,vec2 uv){
 float fibres=(sin(uv.x*935.)+sin(uv.y*921.))*(1.-smoothstep(.00037,.003,max(length(dFdx(uv)),length(dFdy(uv)))));
 return p*(.948+gr*.093+.026*fibres);
}
vec3 geology(vec3 base,vec3 p,vec3 n,bool land){
 vec3 w=pow(abs(n),vec3(3.));
 w/=max(.001,w.x+w.y+w.z);
 vec2 top=mat2(.899,.438,-.438,.899)*p.xz;
 vec2 side=vec2(p.z+.23*p.y,-p.y),front=vec2(p.x-.11*p.y,-p.y);
 vec2 shift=vec2(fb(top*.181),fb(top*.217+31.75));
 vec3 cliff=tiled(1,side/vec2(7.7,3.98)+shift*.09)*w.x+tiled(1,front/vec2(8.42,3.95)+shift*.067)*w.z;
 vec3 ground=tiled(14,top/vec2(10.3,5.1)+shift*.34);
 vec3 fine=tiled(12,(p.xz+p.y*vec2(.33,-.74)+shift*.15)/vec2(1.48,1.14));
 vec3 rockColor=(cliff*1.77+w.y*mix(ground*.87,fine*1.79,land?.25:.73));
 float slopeFade=smoothstep(.35,.91,w.y);
 vec3 k=mix(base,rockColor,land?.46:.58);
 k=mix(k,base*(.54+fb(top*.6)*.91),.14+.15*smoothstep(12.,188.,length(p-eye)));
 if(land){
   float mask=fb(p.xz*.25+shift);
   vec3 moss=mix(vec3(.335,.321,.187),vec3(.629,.527,.371),smoothstep(.19,.616,mask));
   k=mix(k,k*(.224+1.31*moss),.73*slopeFade);
 }
 k*=.765+.389*fb(p.xz*4.3+p.y)+.11*fb(p.xz*53.6);
 k*=.73+.27*smoothstep(.04,.77,p.y);
 return k;
}
void main(){
 if(P.y<-.01)discard;
 if(pass==3&&(K==6||K==10||P.y<waterY-.009))discard;
 float lf=1.;
 if(K==47){lf=texture(leaves,leafUV).r;if(lf<.23)discard;}
 if(pass==1||pass==2){outColor=vec4(1.);return;}
 vec3 d=normalize(P-eye),n=N*inversesqrt(max(.0000001,dot(N,N))),k=C;
 if(dot(n,d)>0.)n=-n;
 if(K==6||K==10){outColor=vec4(water(d,K==10,P),1.);return;}
 if(K==9){outColor=vec4(1.,light==0?.976:.909,light==0?.796:.647,1.);return;}
 vec2 uv=abs(n.y)>.68?P.xz:(abs(n.x)>abs(n.z)?P.zy:P.xy);
 float gr=fb(uv*43.2);
 float rough=.82,shine=.48,translucency=0.;
 bool cliff=K==46||K==3, leavesM=K==47||K==48;
 float bump=.00045;
 if(K==0){
   k*=.941+.107*gr+.082*(fb(uv*3.)-.5);
   if(k.r>.57){
    k*=.955+.09*fb(uv*1.13);
    bump=.0052;
   }
   if(k.r<.36){rough=.57;shine=.75;}
 }
 if(K==1||K==12){bump=.027;rough=.847;k*=.965+.083*gr;}
 if(K==2){
   vec2 space=hotelSpace(P.xz-vec2(3.,0.));
   vec2 u=(abs(P.y-25.)<.08?space:uv)/vec2(1.24,.816);
   u.x+=.5*mod(floor(u.y),2.);
   vec2 f=abs(fract(u)-.5);
   float grout=smoothstep(.493,.5,max(f.x,f.y))*(1.-smoothstep(4.,22.,length(P-eye)));
   k*=.942+.057*hash(floor(u))+.073*(gr-.5)-.21*grout;
   rough=.662;shine=.68;bump=.0032;
 }
 if(cliff){bump=.042;k*=.78+.41*gr;}
 if(K==45){k*=.845+.272*gr;bump=.0045;rough=.73;}
 if(K==4||K==17){
   vec2 w=abs(n.y)>.68?hotelSpace(uv):uv;
   k*=.872+.26*fb(w*vec2(3.66,84.6));
   bump=.0023;rough=.548;shine=.69;
 }
 if(K==7||K==8||K==53||K==54){k=textile(k,gr,uv);bump=.0027;shine=.24;translucency=K==7?.46:.145;}
 if(K==54){
   vec2 loc=uv*vec2(104.,164.);
   float braid=sin(loc.x*3.1416)*cos(loc.y*3.1416);
   k*=.97+.19*braid*(1.-smoothstep(.003,.012,length(fwidth(uv))));bump=.005;rough=.64;
 }
 if(K==11)k*=.915+.185*gr;
 if(K==5){rough=.125;shine=1.;bump=.0;}
 if(K==49){k*=.89+.14*gr+.102*fb(uv*8.);rough=.655;bump=.003;}
 if(K==55){k=mix(k,vec3(.289,.246,.165),.52*fb(uv*4.23));k*=.871+.224*gr+.14*(fb(uv*29.+13.)-.36);rough=.396;shine=1.28;bump=.002;}
 if(leavesM){k*=K==47?.60+.693*lf:.86+.233*gr;translucency=.683;rough=.68;shine=.35;bump=0.;}
 if(mapped>0.){
   if(cliff)k=geology(C,P,n,K==46);
   else if(!leavesM&&K<44)k=wallData(K,k,P,n,uv);
 }
 if(K==2){
    vec2 b=hotelSpace(P.xz-vec2(3.,0.));
    float ins=smoothstep(-3.85,-2.36,b.x)*(1.-smoothstep(17.,18.,abs(b.y)));
    k*=mix(vec3(.871,.875,.885),vec3(.943,.931,.914),ins);
    k*=1.+.093*(gr-.5);
 }
 if(K==62){rough=.395;shine=.71;bump=.0001;} if(K==56){rough=.144;shine=1.27;}
 if(K==57){rough=.277;shine=.86;}
 // Surface gradients turn texture relief into camera-independent shading normals.
 float lum=dot(k,vec3(.242,.68,.078));
 float height=bump*(lum+.116*gr);
 vec3 dx=dFdx(P),dy=dFdy(P);
 vec3 t=cross(dy,n),b=cross(n,dx);
 float det=dot(dx,t);
 vec3 delta=(dFdx(height)*t+dFdy(height)*b)*sign(det)/max(1.e-9,abs(det));
 float s=length(delta);
 n=normalize(n-delta*(.49/max(.49,s))*(1.-smoothstep(13.,43.,length(P-eye))));
 vec3 linearColor=radiance(k,n,P,rough,shine,translucency);
 if(K==5){
    vec3 r=reflect(d,n);
    float h=.21+.44*pow(1.-abs(dot(d,n)),3.);
    vec3 refl=mix(vec3(.183,.225,.204),sky(r),smoothstep(-.123,.042,r.y));
    linearColor=mix(linearColor,refl*refl,h);
    linearColor+=vec3(.068,.056,.046)*(light==2?2.16:.38);
 }
 if(K>=20&&K<44){
   vec3 r=reflect(d,n);
   vec3 reflection=mix(vec3(.245,.263,.261),sky(r),smoothstep(-.1,.14,r.y));
   float fres=pow(max(0.,1.-abs(dot(d,n))),3.);
   linearColor=linearColor*.48+k*k*(light==2?vec3(.95,.65,.41):vec3(.611));
   linearColor=mix(linearColor,reflection*reflection,.041+.23*fres);
 }
 if(K==56||K==57){
    vec3 r=reflect(d,n);
    float f=pow(1.-sat(dot(-d,n)),2.55);
    linearColor+=sky(r)*(.043+.235*f)*(K==56?1.:.44);
 }
 if(K==14||K==15)linearColor+=k*k*.61;
 if(light>0){
   vec2 rel=hotelSpace(P.xz-vec2(3.,0.));
   float lobe=(1.-smoothstep(3.,7.,abs(rel.x-1.6)))*(1.-smoothstep(16.,19.,abs(rel.y)))*smoothstep(21.,24.,P.y)*(1.-smoothstep(28.,29.,P.y));
   linearColor+=k*k*vec3(.384,.216,.1)*lobe*(light==2?1.:.16);
 }
 vec2 hotelUV=hotelSpace(P.xz-vec2(3.,0.));
 float interior=(1.-smoothstep(5.35,6.11,hotelUV.x))*smoothstep(-3.31,-2.62,hotelUV.x)*smoothstep(1.71,2.38,abs(hotelUV.y))*(1.-smoothstep(17.39,17.87,abs(hotelUV.y)))*smoothstep(24.65,24.98,P.y)*(1.-smoothstep(28.57,28.82,P.y));
 // Broad light from the open wall, a warmer cast from the timber and a grazing reflection on limestone.
 if(interior>0.){
   float roomFalloff=1.-smoothstep(-2.51,7.8,hotelUV.x);
   float nearWall=min(5.52-hotelUV.x,min(abs(hotelUV.y)-2.15,17.56-abs(hotelUV.y)));
   float contact=clamp(min(nearWall,min(P.y-25.,28.67-P.y)),.0,.62);
   float gradient=.29+.38*roomFalloff;
   vec3 fireplace=light==2?vec3(.453,.249,.083):vec3(.413,.347,.271);
   float visibility=smoothstep(.03,1.,contact+.13);
   if(abs(n.y)>.68)visibility=.52+.48*smoothstep(-.05,.74,nearWall);
   else if(nearWall<.12)visibility=.53+.47*smoothstep(0.,.59,min(P.y-25.,28.67-P.y));
   linearColor+=k*k*fireplace*gradient*interior*visibility;
   if(light==0)linearColor+=k*k*(.123+.092*roomFalloff)*interior*visibility;
 }
 vec3 color=tonemap(sensor(linearColor),P);
 if(K==2&&pass==0&&abs(P.y-waterY)<.111&&abs(n.y)>.94&&eye.y>waterY){
    vec2 tex=gl_FragCoord.xy/viewport;
    vec3 r=reflect(d,n);
    vec4 mirror=textureLod(reflectedMap,clamp(tex+(gr-.49)*vec2(.002,.006),.001,.999),2.72+1.6*gr);
    vec3 reflected=mirror.rgb+sky(r)*(1.-mirror.a);
    float amount=mix(.018,.077,interior)+(.044+.21*interior)*pow(1.-sat(dot(-d,n)),3.34);
    color=mix(color,reflected,amount*(.91+.173*gr));
    if(interior>.0&&setting==0){
      vec2 distanceTo=abs(mod(hotelUV-vec2(-1.74,4.63)+vec2(1.45,1.79),vec2(2.90,3.58))-vec2(1.45,1.79));
      float ao=1.-smoothstep(.0,.85,length(distanceTo*vec2(1.,.72)));
      color*=1.-.21*ao*interior;
    }
 }

 if(K==50)color*=1.08;if(K==62){color*=1.03;color+=.054*pow(1.-abs(dot(n,d)),2.0);}

 if(party>=5){
 vec2 v=hotelSpace(P.xz-vec2(3.,0.));
 float dx=abs(v.x+6.55), dz=abs(v.y);
 if(party==5){
 float spots=(1.-smoothstep(.2,2.25,dx))*(1.-smoothstep(8.9,11.3,dz)) * smoothstep(.5,2.,dz);
 float ring=.77+.23*cos((dz-3.)*2.17);
 float table=1.-smoothstep(.1,1.04,abs(P.y-25.91));
 color+=k*vec3(.69,.46,.236)*spots*ring*(light==2?1.:.39)*(.75+.28*table);
 }
 if(party==7)v=vec2(dot(P.xz-vec2(-79.,53.),vec2(.95824,-.28595)),dot(P.xz-vec2(-79.,53.),vec2(.28595,.95824)));
 vec2 q=party==7?vec2(v.y+3.85,5.1-v.x):vec2(v.x+6.42,v.y+13.25);
 float fade=(1.-smoothstep(1.7,3.8,abs(q.x)))*(1.-smoothstep(1.5,party==5?3.5:11.,abs(q.y)));
 float pulse=.5+.5*cos(q.x*2.7+time*3.29867)*cos(q.y*1.7+time*6.59734);
 color+=fade*k*mix(vec3(.084,.160,.287),vec3(.38,.337,.263),pulse)*(light==0?.45:1.);
 if(K==17)color+=fade*vec3(.034,.083,.15)*pulse;
 }
 if(party==4){
 vec2 v=hotelSpace(P.xz-vec2(3.,0.));
 float t=1.-smoothstep(4.2,8.5,length((v-vec2(.3,-9.6))*vec2(1.35,.8)));
 float a=.5+.5*sin(v.x*1.5+time*.9+P.y)*cos(v.y*1.24+time*1.3);
 vec3 fixture=mix(vec3(.08,.14,.24),vec3(.26,.251,.18),a);
 color+=t*k*fixture*1.3;
 if(K==17)color+=t*.08*vec3(1.,.51,.22)*(1.+sin(v.y*3.+time));
 }
 if((K==2||K==8)&&n.y>.9){
  vec2 rel=P.xz-vec2(-46.,21.);
  vec2 loc=vec2(dot(rel,vec2(.497571,.867423)),dot(rel,vec2(-.867423,.497571)));
  if(setting==1&&abs(P.y-9.3)<.09&&abs(loc.x)<4.4&&loc.y>2.7&&loc.y<9.25){
    vec2 h=vec2(abs(loc.x)-1.16,loc.y-3.66);
    vec2 a=h-clamp(round(h/vec2(.654,1.19)),vec2(0.),vec2(loc.x<0.?3.:4.,4.))*vec2(.654,1.19);
    color*=1.-.23*exp(-dot(a,a)*9.);
  }
  vec2 b=P.xz-vec2(3.,0.);
  vec2 d2=vec2(dot(b,vec2(.96891,-.2474)),dot(b,vec2(.2474,.96891)));
  if(setting==1&&abs(P.y-25.)<.08&&d2.x> -3.1&&d2.x<5.4&&d2.y>2.15&&d2.y<17.5){
    float side=abs(mod(d2.x+3.22,2.92)-1.46);color*=.7+.3*smoothstep(.35,1.34,side);
  }
 }
 if(K==5)color+=k*.092;
 outColor=vec4(color,1.);
}`.replace('smootH','smoothstep').replace('upDir','vec3(0.,1.,0.)');
const skyV=`out vec2 pos;
void main(){pos=vec2(gl_VertexID==1?3.:-1.,gl_VertexID==2?3.:-1.);gl_Position=vec4(pos,.999999,1.);}`;
const skyF=frag+meshF.slice(meshF.indexOf("vec3 water("),meshF.indexOf("vec3 textile("))+`in vec2 pos;void main(){vec3 d=normalize(cam*vec3(pos/lens,1.));vec3 c=sky(d); if(d.y<-.00001)c=mix(c,water(d,true,eye-d*eye.y/d.y),smoothstep(.0001,.0049,-d.y));outColor=vec4(c,1.);}`;
// Perspective Jacobian projects each ellipsoidal covariance into the view plane.
const splatV=shared+`
layout(location=0) in vec3 mu;
layout(location=1) in vec3 sig;
layout(location=2) in vec3 rgb;
layout(location=3) in float opacity;
out vec2 st;out vec3 color;out float opa;out vec3 center;
void main(){
 center=mu;color=rgb;opa=opacity;
 vec3 v=(mu-eye)*cam;
 vec2 t=vec2((gl_VertexID==1||gl_VertexID==3)?1.:-1.,gl_VertexID>1?1.:-1.);
 st=2.46*t;
 if(v.z<.12||any(greaterThan(abs(v.xy)*lens,vec2(v.z)+sig.xy*5.))){gl_Position=vec4(3.,3.,3.,1.);return;}
 vec3 gx=sig*(cam[0]-cam[2]*v.x/v.z)*lens.x;
 vec3 gy=sig*(cam[1]-cam[2]*v.y/v.z)*lens.y;
 float l=sqrt(dot(gx,gx)+.0000001),m=dot(gx,gy)/l,o=sqrt(max(.0000001,dot(gy,gy)-m*m));
 gl_Position=project(mu);gl_Position.xy+=vec2(l*st.x,m*st.x+o*st.y);
}`;
const splatF=frag+`
in vec2 st;in vec3 color,center;in float opa;
void main(){float v=dot(st,st);if(v>6.04)discard;
 vec3 n=normalize(cam*vec3(st*.61,-1.)+vec3(0.,1.,0.));
 vec3 k=illuminate(color,n,center);
 outColor=vec4(k,opa*exp(-.64*v)*(.64+.36*ns(st*6.)));}`;
function sorted(eye,forward,vlen,src,out,index,hist){
 hist.fill(0);let offset=dot(eye,forward);
 for(let i=0,j=0;i<vlen;i+=10,j++){let b=cl(floor((src[i]*forward[0]+src[i+1]*forward[1]+src[i+2]*forward[2]-offset)*24),0,8191);hist[b]++;index[j]=b}
 let at=0;for(let i=8191;i>=0;i--){let n=hist[i];hist[i]=at;at+=n}
 for(let i=0,j=0;i<vlen;i+=10,j++){let k=hist[index[j]]++*10;for(let t=0;t<10;t++)out[k+t]=src[i+t]}
 return out
}
const gs=new Float32Array(gauss.length),ix=new Uint16Array(gauss.length/10),hist=new Int32Array(8192);
const clearCloud=new Float32Array(chapelCloud-(potsEnd-potsStart));clearCloud.set(gauss.subarray(0,potsStart));clearCloud.set(gauss.subarray(potsEnd,chapelCloud),potsStart);
const cloudLength=(on,k)=>on?(k>=5?clearCloud.length:gauss.length):decorStart;
const sortScene=(eye,f,on,k)=>sorted(eye,f,cloudLength(on,k),on&&k>=5?clearCloud:gauss,gs,ix,hist);


const postV=skyV,postF=`in vec2 pos;
uniform highp sampler2D colTex, zTex;
uniform vec2 viewport,lens;
uniform int light, quality;
out vec4 outColor;
float luma(vec3 x){return dot(x,vec3(.27,.65,.08));}
vec3 loc(vec2 uv){
 float z=.163/max(.0000385,1.0000385-textureLod(zTex,uv,0.).x);
 return vec3((uv*2.-1.)/lens,1.)*z;
}
float occlusion(vec2 st,vec2 px){
 vec3 q=loc(st);
 if(q.z>=120.)return 1.;
 vec3 xa=loc(st+vec2(px.x,0.))-q,xb=q-loc(st-vec2(px.x,0.));
 vec3 ya=loc(st+vec2(0.,px.y))-q,yb=q-loc(st-vec2(0.,px.y));
 vec3 n=normalize(cross(abs(ya.z)<abs(yb.z)?ya:yb,abs(xa.z)<abs(xb.z)?xa:xb));
 if(dot(n,q)>0.)n=-n;
 float radius=mix(.465,1.62,smoothstep(5.,30.,q.z));
 float scale=clamp(.5*radius*lens.y*viewport.y/q.z,5.,94.);
 float sum=0.;
 vec2 dir=vec2(.9063,.4226);
 float j=fract(dot(mod(gl_FragCoord.xy,2.),vec2(.741,.568)))*1.5;
 dir=mat2(cos(j),sin(j),-sin(j),cos(j))*dir;
 int count=quality>0?16:9;
 for(int i=0;i<16;i++){
   if(i>=count)break;
   float t=(float(i)+.51)/float(count);
   dir=mat2(-.73737,.67549,-.67549,-.73737)*dir;
   vec2 at=st+px*round(dir*(1.72+scale*t*t));
   vec3 to=loc(at)-q;
   float r=length(to);
   float h=dot(n,to)/max(r,.0001);
   sum+=max(0.,h-.069)*max(0.,1.-r/radius)*smoothstep(.00024,.003,r);
 }
 return max(.46,1.-1.65*sum/float(count));
}
vec3 readCol(vec2 uv){return textureLod(colTex,uv,0.).rgb;}
void main(){
 vec2 uv=pos*.5+.5,px=1./viewport;
 vec3 c=readCol(uv);
 vec3 nw=readCol(uv-px*.68),ne=readCol(uv+vec2(.68,-.68)*px),sw=readCol(uv+vec2(-.68,.68)*px),se=readCol(uv+px*.68);
 float a=luma(nw),b=luma(ne),d=luma(sw),e=luma(se),m=luma(c);
 float l=min(min(a,b),min(d,e)),h=max(max(a,b),max(d,e));
 vec2 v=vec2(-(a+b-d-e),a+d-b-e);v=clamp(v/(min(abs(v.x),abs(v.y))+.044*(a+b+d+e)+.007),vec2(-4.),vec2(4.))*px;
 vec3 smooth1=.5*(readCol(uv+v*.176)+readCol(uv-v*.176));
 vec3 smooth2=.5*smooth1+.25*(readCol(uv+v*.48)+readCol(uv-v*.48));
 vec3 edge=(luma(smooth2)<min(m,l)||luma(smooth2)>max(h,m))?smooth1:smooth2;
 c=mix(c,edge,smoothstep(.056,.226,h-l)*.79);
 c*=occlusion(uv,px);
 vec3 wide=textureLod(colTex,uv,4.).rgb;
 vec3 medium=textureLod(colTex,uv,2.).rgb;
 float bloom=light==2?.59:.31;
 c+=max(vec3(0.),medium-.705)*bloom*.51+max(vec3(0.),wide-.56)*bloom*.46;
 c+=max(vec3(0.),textureLod(colTex,uv,6.).rgb-.53)*bloom*.23;
 c+=clamp(c-medium,vec3(-.14),vec3(.14))*.058;
 float y=luma(c);
 c=mix(vec3(y),c,.908);
 c*=1.014-.104*dot(pos*vec2(.777,1.),pos*vec2(.777,1.));
 c=(c-.37)*1.066+.373;
 c+=vec3(.009,.014,.025)*max(0.,1.-y*3.);
 float gr=fract(52.982*.01*100.*fract(dot(gl_FragCoord.xy,vec2(.06711056,.00583715))))-.5;
 c+=gr*(.012+.009*(1.-y));
 outColor=vec4(clamp(c,.0,1.),1.);
}
`;
const depthF=`in vec3 P;flat in int K;in vec2 leafUV;uniform highp sampler2D leaves;
out vec4 outColor;
void main(){if(P.y<-.01)discard;if(K==47&&texture(leaves,leafUV).r<.23)discard;outColor=vec4(1.);}`;

// The same 45 adults are posed in eight independent arrangements. All lengths in metres.
const roles=['Getting ready','Welcome drinks','Ceremony','Dinner','Dancing'],eventView=[12,2,5,3,11];
function settingFor(i){return ({2:1,16:5,17:5,18:6,19:6,20:7,21:7,22:5,23:5,3:3,5:2,6:2,11:4,12:0,13:0,14:1,15:4})[i]}
let stage=0,attendees=45,partyTime=0,running=true,mapped=true;
const stepPath=smoothRoute(walkDown,7),stepLen=[0];
for(let i=1;i<stepPath.length;i++)stepLen.push(stepLen[i-1]+hypot(...sub(stepPath[i],stepPath[i-1])));
function onPath(t){let i=1;while(stepLen[i]<t)i++;return lerp(stepPath[i-1],stepPath[i],(t-stepLen[i-1])/(stepLen[i]-stepLen[i-1]))}
const pods=[[-6.3,-4.05],[-8.37,-1.37],[-5.58,-1.09],[-7.98,2.4],[-5.36,2.06],[-7.72,5.48],[-5.43,6.11],[-7.32,8.85],[-5.51,10.96]];
const poseList=(mode,t,n)=>{
 if(mode>=5)return poolPoses(mode,t,n);let out=[];
 function person(pos,yaw,task,phase=0){out.push({pos,yaw,task,phase})}
 function chair(i){let j=i%9,r=floor(i/9),s=j<4?-1:1;
 person(chapel(s*(1.16+.654*(j<4?3-j:j-4)),3.66+r*1.19),ca+PI,'listen')}
 for(let i=0;i<45;i++){
 if(mode===2){chair(i);continue}
 if(mode===3){let x=-1.76+2.92*floor(i/15),j=i%15,s=j%2?1:-1;person(hotel(x+(j===14?0:s*.763),j===14?13.11:9.93+(floor(j/2)-3)*.784),hotelA+(j===14?PI:-s*PI/2),'eat');continue}
 if(mode===4){
 if(i<35){let a=i%5,j=floor(i/5);
 let X=-1.99+a*.85+.063*sin(i*1.8)+.065*cos(3.55*t+i),Z=-6.47-j*1.061+.14*cos(i*1.52)+.08*sin(t*2.9+i);
 person(hotel(X,Z,.026),hotelA+PI*(j%2?0:1)+.46*sin(i*7.5)+.28*sin(2*t+i),'dance')}
 else if(i<42)person(hotel(2.19,-6.33-(i-35)*1.14),hotelA-1.6+.44*sin(i),'sip');
 else person(hotel(-1.85+(i-42)*1.39,-4.56),hotelA+PI,'sip');continue}
 if(mode===1){
 let j=floor(i/5),a=TAU*(i%5)/5+j*1.62+.05*cos(t*.56+i);
 let [x,z]=pods[j],r=.82+.079*sin(i*8);
 person(hotel(x+sin(a)*r,z+cos(a)*r),hotelA+a+PI+.19*sin(i*7.4),'sip');continue}
 if(i<14){
 let l=stepLen.at(-1)-17,u=((i*l/14+t*1.12)%(2*l)),rev=u>l,s=rev?2*l-u:u;let v=onPath(s+3),d=unit(sub(onPath(s+3.09),v));
 person([v[0]+(rev?-.44:.44)*d[2],v[1]+.017,v[2]-(rev?-.44:.44)*d[0]],atan2(d[0],d[2])+(rev?PI:0),i%4?'walk':'bouquet',t*5.36+i*3.4)}
 else if(i<22){
 let j=i-14,t0=(j*3.5+t*1.03)%28,u=t0>14?28-t0:t0;
 person(hotel(12.45-u,t0>14?.48:-.48),hotelA+(t0>14?PI/2:-PI/2),j%3?'walk':'bouquet',t*5.2+j)}
 else if(i<28){let a=(i-22)*TAU/6;person(hotel(-6.48+1.25*sin(a),3.89+1.25*cos(a)),hotelA+a+PI,'sip')}
 else if(i<39)chair([1,4,5,8,9,12,16,19,23,26,34][i-28]);
 else if(i===39||i===40){let s=i===39?-1:1;person(chapel(s*.96,2.15),ca+PI+s*.17,'arrange')}
 else if(i===41){let u=t*.88%10;person(chapel(0,3.8+(u<5?5-u:u-5),.036),ca+(u<5?PI:0),'bouquet',t*4.82)}
 else {let a=(i-42)*TAU/3;person(chapel(-3.31+.75*sin(a),9.64+.65*cos(a)),ca+PI+a,'chat')}
 }
 return n===45?out:n?out.filter((_,i)=>floor((i+1)*n/45)>floor(i*n/45)):[]
};
let movingBuf=new Float32Array(2**22),floorMarks=[];
const skinTones=[0xe9aa80,0xa96a49,0xe3aa84,0xd18c60,0xbc7d51,0xefbf98,0x905638,0xd59f74],hairTones=[0x3e291c,0x261d1e,0x925935,0xe0b476,0x5d3623,0x33231c,0xba9560,0x554036,0xccc1aa],
 gowns=[0x141318,0x15141a,0x111016,0x201e24,0x141319],jackets=[0x111016,0x19191c,0x16151a,0x0d0e13,0x171719];
const segmentCache=Array.from({length:15},(_,n)=>Array.from({length:n},(_,i)=>[cos(i*TAU/n),sin(i*TAU/n)]));
function actor(person,i,t){
 let {yaw,task,phase,pos}=person;
 let dj=task==='dj';let host=i===50,dress=!host&&!dj&&(i*17%45)<23,sit=task==='eat'||task==='listen',walk=task==='walk'||task==='bouquet',dance=task==='dance',fix=task==='arrange',sip=task==='sip',bouq=task==='bouquet';
 let sw=sin(t*1.76+i*2.56),sway=sin(t*(dance?3.29867:3.57)+i),hop=sin((dance?13.19469:7.14)*t+(i%3)*.33),stride=sin(phase),r=dance?.105*sway:walk?.03*stride:.017*sw;
 let sc=(dress?.961:1.027)+.047*cos(i*1.31),sk=skinTones[(i*19+3)%8],hair=hairTones[(i*5+1)%9],suit=dress?gowns[(i*5+8)%5]:jackets[(i*3+2)%5],pants=dress?sk:col(suit,.87),shoe=dress?0x866044:0x362b26;
 if(host){sc=1.062;sk=0xe6a57b;hair=0x291e1a;suit=0xfffaeb;pants=0x15141b;r*=.57}shoe=0x100e13;if(i===51)sc=1.005;let [X,Y,Z]=pos,A=cos(yaw)*sc,B=sin(yaw)*sc,h=sit?.592/sc:.932+(dance?-.055+.046*hop:walk?(host?.011:.02)*cos(phase*2):0),lean=dj?.084+.025*sway:fix?.19+.08*sw:sit?.037:0;
 let point=(x,y,z)=>[X+x*A+z*B,Y+y*sc,Z+z*A-x*B];
 // Elliptical sections, with independent hips, knees, ankles, shoulders, elbows and wrists.
 function loft(k,rows,n=8){
 let w=segmentCache[n],cc=C(k),prev,lastNorm=null,q=-1;
 for(let [x,y,z,rx,rz] of rows){
 let row=w.map(([a,b])=>point(x+a*rx,y,z+b*rz));
 q++;let bot=rows[max(0,q-1)],top=rows[min(q+1,rows.length-1)];
 let slope=.5*(bot[3]+bot[4]-top[3]-top[4])/max(.009,top[1]-bot[1]);
 let norms=w.map(([a,b])=>{let l=(rx+rz)<.001?(slope<0?-5:5):slope;let len=1/sqrt(1+l*l);return [(a*A+b*B)*len/sc,l*len,(b*A-a*B)*len/sc]});
 function emit(p,N){buf[len++]=p[0];buf[len++]=p[1];buf[len++]=p[2];buf[len++]=N[0];buf[len++]=N[1];buf[len++]=N[2];buf[len++]=cc[0];buf[len++]=cc[1];buf[len++]=cc[2];buf[len++]=50}
 if(prev)for(let j=0;j<n;j++){let v=(j+1)%n;emit(prev[j],lastNorm[j]);emit(row[j],norms[j]);emit(row[v],norms[v]);emit(prev[j],lastNorm[j]);emit(row[v],norms[v]);emit(prev[v],lastNorm[v])}
 prev=row;lastNorm=norms}
 }
 function egg(x,y,z,rx,ry,rz,k,n=7){loft(k,[[x,y-ry,z,0,0],[x,y-ry*.37,z,rx*.93,rz*.92],[x,y+ry*.37,z,rx,rz],[x,y+ry,z,0,0]],n)}
 function bone(a,b,rad,end,k){let [x,y,z]=a,[u,v,w]=b,dx=u-x,dy=v-y,dz=w-z,mag=hypot(dx,dy,dz)||1,ux=dz,uz=-dx;
 let d=hypot(ux,uz);if(d<.00001){ux=1;uz=0}else{ux/=d;uz/=d}
 let vx=dy*uz/mag,vy=(dz*ux-dx*uz)/mag,vz=-dy*ux/mag,last,last2;
 for(let j=0;j<=6;j++){let [a,b]=segmentCache[6][j%6],px=ux*a+b*vx,py=b*vy,pz=uz*a+b*vz;
 let p=point(x+px*rad,y+py*rad,z+pz*rad),q=point(u+px*end,v+py*end,w+pz*end);
 if(j)quad(last,p,q,last2,k,50);last=p;last2=q}
 }
 if(i===51){brideAt({person,point,bone,egg,loft,t,phase,walk,dance});return}let hip=r*.48,sh=h+.49-lean*.55,neck=h+.54-lean*.61;
 for(let s of [-1,1]){
 let dy=dance?.08*max(0,s*hop):walk?(host?.074:.131)*max(0,s*cos(phase)):0,step=walk?s*stride*(host?.225:.316):dance?s*.095*sway:0;
 let x=s*(host?(dance?.184:.112):dance?.165:.105),z=sit?.405:step;
 let knee=[x,h*.535+(sit?.248:dy*.43),sit?.365:.043+step*.49+dy*.57],ank=[x,.071+dy,z];
 if(host)egg(...knee,.08,.08,.08,pants,8);if(host){
 let top=hip+s*.085, bend=step*.23;
 loft(pants,[[knee[0],knee[1]-.015,knee[2],.079,.077],[mix(top,knee[0],.57),h-.24,bend+.009,.086,.093],[top,h-.126,bend*.58,.088,.096],[top,h-.06,.002,.083,.086],[top,h-.037,0,.068,.071]],12);
 }else if(!dress||sit||i%3===1)bone([hip+s*.097,h,-.007],knee,.103,.08,dress?suit:pants);
 bone(knee,ank,dress?.059:.076,dress?.035:.056,pants);
 egg(x,.053+dy,z+.051,.065,.054,.147,shoe,6);
 }
 if(dress&&!sit){
 let long=i%3!==1,bot=long?.105:.41;
 loft(suit,[[0,bot,0,.248,long?.273:.193],[hip,h-.105,0,.193,.151],[hip,h+.123,0,.151,.117]],10)}
 else if(dress)loft(suit,[[0,h-.19,.291,.222,.145],[0,h-.02,.21,.218,.268],[hip,h+.056,0,.177,.146]],8);
 if(host){
 loft(suit,[[hip,h-.121,0,.191,.144],[hip,h-.117,0,.208,.164],[hip,h-.061,0,.202,.159],[hip,h+.147,.006,.165,.135],[r,h+.341,0,.201,.137],[r,sh-.025,0,.225,.113],[r,sh,0,.216,.104],[r,neck,0,.073,.077]],14);
 }else loft(suit,[[hip,h-.095,-.014,.197,.139],[hip,h+.137,.01,.155,.13],[r,h+.341-lean*.21,lean*.71,.198,.142],[r,sh,lean,dress?.167:.224,.103],[r,neck,lean,.073,.077]]);
 bone([r,sh,lean],[r,neck+.077,lean+.024],.065,.058,sk);
 if(!dress){
 let a=point(r-.065,sh+.004,lean+.111),b=point(r+.065,sh+.004,lean+.111),c=point(r,h+.236,lean*.76+.158);
 tri(a,b,c,0xfff8ea,50);if(!host)bone([r,sh,lean+.119],[r,h+.27,.158+lean*.76],.029,.019,0x100f12)}
 else {bone([r-.107,sh-.01,lean+.094],[r,sh-.086,lean+.144],.008,.009,0xffdb94);bone([r+.107,sh-.01,lean+.094],[r,sh-.086,lean+.144],.008,.009,0xffdb94)}
 let head=neck+.13+(dance?.019*sway:.011*sw),zh=lean+.033,turn=host?.115*sw:.45*sw+.21*sin(t*1.12+i*7);
 let hX=r+.022*turn;
 loft(sk,[[hX,head-.127,zh+.027,.045,.054],[hX,head-.058,zh,.093,.106],[hX,head+.062,zh,.103,.111],[hX,head+.126,zh,.036,.044]],10);
 egg(hX+sin(turn)*.104,head-.026,zh+.111*cos(turn),.019,.025,.02,sk,5);
 egg(hX+sin(turn)*.104,head-.061,zh+.105*cos(turn),.029,.006,.009,dress?0x9a4935:0x9a5640,6);
 for(let v of [-1,1])egg(hX+sin(turn)*.102+v*.039*cos(turn),head+.005,zh+.106*cos(turn)-v*.039*sin(turn),.01,.006,.007,0x392f2a,4);
 loft(hair,[[hX,head+.029,zh-.012,.107,.116],[hX,head+.099,zh-.01,.11,.116],[hX,head+.141,zh-.019,.081,.082],[hX,head+.156,zh-.024,0,0]],10);
 egg(hX-.024*turn,head-(dress&&i%3===0?.092:.008),zh-.069,.11,dress&&i%3===0?.211:.113,.084,hair);
 for(let s of [-1,1]){
 egg(hX+s*.096,head-.011,zh,.018,.036,.023,sk,5);
 if(dress)egg(hX+s*.106,head-.054,zh+.005,.012,.017,.012,0xf6d792,4);
 if(dress&&i%3!==2)egg(hX+s*.085,head-.018,zh-.012,.028,.093,.058,hair,6)}
 if(host)tailor({point,hip,r,sh,h,head,zh,turn,hX,phase,sw,t,lean,egg,loft,bone,sc,yaw});
 if(dj){for(let s of [-1,1]){egg(hX+s*.122,head,zh,.038,.071,.061,0x211d1e);bone([hX+s*.128,head,zh],[hX+s*.085,head+.135,zh],.018,.017,0x242123)}bone([hX-.085,head+.135,zh],[hX+.085,head+.135,zh],.018,.018,0x242123)}
 if(dress&&i%3===2)egg(hX,head+.102,zh-.135,.087,.078,.079,hair);
 for(let s of [-1,1]){
 let up=dance&&(host?s===1:((s>0?i%3:i%5)===0)),hold=(sip||task==='eat'||bouq)&&s===1,front=fix||bouq,el=[r+s*.235,sh-.28,lean+.016],hand=[hip+s*.236,h-.08,0];
 if(walk&&!bouq){el[2]=-.122*stride*s;hand[2]=-.249*stride*s+.025}
 if(sit){el=[r+s*.224,h+.103,.111];hand=[s*.141,h+.039+.017*sw,.32]}
 if(task==='chat'){el[2]=.048;hand=[r+s*.18,h+.21+.09*sw,.263]}
 if(hold||front){el=[r+s*.214,sh-.29,lean+.043];hand=[r+s*(front?.077:.132),sh-(fix?.441+.125*sw:hold?.218-.079*sw:.258),lean+.282]}
 if(dj){el=[r+s*.265,sh-.26,.154];hand=[s*(.22+.126*sin(t*1.89+s)),1.09/sc+.017*sw,.46+.082*cos(t+s)]}
 if(dance){el=[r+s*(up?.358:.32),sh+(up?.173:-.139)+.06*sway,.06+s*.061*sw];hand=[r+s*(up?.285:.295)+.081*sw,el[1]+.25+.039*hop,.193+.105*sway]}
 if(host&&s===1&&person.contact){el=[r+.251,sh-.268,.035];hand=person.contact}let arm=dress?sk:suit;bone([r+s*.15,sh-.035,lean],el,dress?.068:.083,dress?.045:.06,arm);egg(...el,dress?.046:.061,dress?.046:.061,dress?.046:.061,arm,7);bone(el,hand,dress?.048:.061,.039,arm);egg(...hand,.044,.059,.046,sk,5);
 if(hold&&!bouq){let [x,y,z]=hand;bone(hand,[x,y+.089,z],.007,.009,0xd6d2bf);bone([x,y+.067,z],[x,y+.149,z],.017,.041,0xe6b569)}
 }
 if(fix||bouq){let y=sh-(fix?.441+.125*sw:.225);
 for(let j=0;j<6;j++){let x=r+.1*cos(j*2.4),z=lean+.32+.076*sin(j*2.4);bone([r,y-.091,lean+.28],[x,y+.14,z],.012,.013,0x657040);egg(x,y+.122+.044*sin(j),z,.072,.062,.07,j%2?0xfffef6:0x9ebdce,5)}}
}

function decorations(k){
 if(k>=5)return poolDecor(k);
 if(k===1)frame(3,H,0,hotelA,()=>{
 for(let j=0;j<pods.length;j++){
 let [x,z]=pods[j];cyl(x,0,z,.32,.052,0x76513d,12);cyl(x,.02,z,.045,1.02,0xae8351);cyl(x,1.02,z,.395,.058,cream,16);
 for(let a of [-1,1]){cyl(x+.2*a,1.078,z,.009,.099,cream,5);cyl(x+.2*a,1.172,z,.024,.094,0xe3bd78,8,0,.044)}
 cyl(x,1.078,z,.074,.182,0x95a391,10,.0,.051);for(let l=0;l<5;l++){let u=x+.061*cos(l*2.52),v=z+.074*sin(l*2.52);line([x,1.21,z],[u,1.433,v],.009,0x636e4c,5);cyl(u,1.403,v,.017,.067,cream,6,0,.046)}}
 });
 if(k===4)frame(3,H,0,hotelA,()=>{
 box(-.23,.013,-9.6,4.52,.026,7.44,0xc99466,17);
 for(let i=0;i<5;i++){
 let x=-2.56+i*1.03;line([x,3.54,-16],[x,3.54,-3.3],.008,beam,4);
 for(let j=0;j<13;j++){let z=-15.82+j*1.02,y=3.38-.24*cos(.8*j);line([x,3.54,z],[x,y,z],.007,beam,4);cyl(x,y-.07,z,.054,.107,cream,8,9,.036)}}
 box(-.42,.563,-15.58,2.25,1.12,.76,0x372b25,4);box(-.42,1.14,-15.58,2.37,.078,.82,beam);box(-.42,.97,-15.18,2.195,.021,.018,cream,9);
 for(let s of [-1,1]){let x=-.42+s*1.75;cyl(-.42+s*.57,1.19,-15.64,.302,.044,0x272427,16);cyl(-.42+s*.57,1.232,-15.64,.107,.004,cushion,12);
 cyl(x,0,-15.62,.043,1.37,iron);box(x,1.62,-15.62,.52,.85,.39,0x211c1c);
 for(let y of [1.435,1.812])line([x,y,-15.48],[x,y,-15.404],.16,0x413b34,12)}
 });
}
let propsCache={};
function peopleMesh(k,t,n,animatedOnly=false){
 let o=buf,ol=len;buf=movingBuf;len=0;
 if(!propsCache[k]){decorations(k);propsCache[k]=buf.slice(0,len)}
 len=0;if(!animatedOnly){buf.set(propsCache[k]);len=propsCache[k].length;}
 let a=poseList(k,t,n);floorMarks=a;
 a.forEach((v,i)=>actor(v,i,t));if(n){let pair=newlyweds(k,t);actor(pair.groom,50,t);actor(pair.bride,51,t)}if(k>=5&&n)actor({pos:k===7?lower(5.78,-3.85):hotel(-6.42,-13.93),yaw:k===7?.29-PI/2:hotelA,task:'dj',phase:0},47,t);
 let out=buf.subarray(0,len);movingBuf=buf;buf=o;len=ol;
 return out
}
function sections(on,k){if(on&&k>=5)return [[0,loungers],[cafeNorthEnd,k===7?coveChairs:chapelDone],...(k===7?[[coveTrees,chapelDone]]:[]),[eventEnd,loungeEnd]];return [[0,on?eventEnd:worldEnd],...(!on?[[eventEnd,geoEnd]]:[]),...(!on||k!==4?[[geoEnd,loungeEnd]]:[]),...(!on||k!==1?[[loungeEnd,cafeEnd]]:[])]}


const lower=(x,z,h=0)=>plus(bio,rot(x,h,z,.29)), longX=-6.55;
roles[3]='Indoor dinner';roles[4]='Lounge';roles.push('Grand dinner','Upper DJ','Cove DJ');eventView.push(23,18,20);
track.push(
 ['Along the tables','Grand dinner · 45 places',hotel(-7.31,13.43,2.38),hotel(-6.48,4.35,1.63),[65,58,63,70,73],'My pick for dinner outdoors. Two linen tables flank a central 3.2 m opening on the line from the entrance to the infinity pool. The booth stays at the north end. Use Floor plan to see every seat and check the service route.'],
 ['Tables from above','Infinity pool · dinner plan',hotel(-19.1,10.5,12.76),hotel(-6.56,.04,.68),[130,58,65,136],'The two tables run parallel to the pool. The north table seats 22. An end chair on the south table brings it to 23. Posts, overhead fabric, lighting and furniture removal all need hotel approval.'],
 ['Upper pool DJ','Infinity pool · proposed party',hotel(-6.21,-8.81,2.22),hotel(-6.42,-13.35,1.12),[65,63,70,72],'The DJ faces down the length of the upper terrace, with the lounge behind the dance area on the hotel side. The floor replaces the north dinner table. Clear the dining setup first.'],
 ['Behind the decks','Upper pool · looking south',hotel(-7.23,-15.31,2.84),hotel(-6.31,-8.82,1.1),[65,58,63,72],'From the booth you can see the dancers, the entrance crossing and the drinks tables beyond. At full attendance, 30 dance and 15 have a drink. The lounge is the indoor alternative.'],
 ['Cove DJ','Lower pool · sunset session',lower(1.98,-3.42,1.71),lower(5.15,-3.85,1.19),[64,128,136,129],'A smaller, early set beside the seafront pool. The booth faces along the narrow deck. Try this as a rotating group of up to 12 guests, with the rest on the upper terrace.'],
 ['The small set','Seafront pool · from the water',lower(-4.77,6.42,5.25),lower(.45,-3.05,.86),[64,128,136,146],'The pool pinches the usable space by the loungers. This concept clears them and keeps the larger group upstairs. Confirm power, access, sound limits and pool separation with the hotel.'],
 ['A seat by the sea','Grand dinner · guest view',hotel(-5.86,5.92,1.32),hotel(-8.04,4.92,1.35),[65,58,63,70],'A guest’s eye level on the hotel side of the south table. Drag to turn toward the sea or down the full length of the table.'],
 ['Grand dinner','Infinity pool · 45 places',hotel(-4.23,13.69,2.61),hotel(-7.83,6.47,1.54),[65,58,63,70],'My pick for dinner outside. Two long tables, a central crossing and a view of the sea. The fabric is optional. The venue would need to approve the rigging and advise on coastal wind.']
);
const cocktails=[[-7.63,3.8],[-5.65,6.91],[-7.49,10.14],[-7.1,-3.32],[-5.61,-6.42],[-7.21,-9.41],[-6.28,-12.49]];
function banquetSeat(i){
 let x=longX,z=(i<22?-1:1)*5.89,s=i%2?1:-1;
 return i===44?[x,z+4.62,PI]:[x+s*.89,z+(floor(i%22/2)-5)*.78,-s*PI/2]
}
function poolPoses(k,t,n){
 let a=[];
 for(let i=0;i<45;i++){
 if(!n||(k!==7&&floor((i+1)*n/45)===floor(i*n/45))||(k===7&&i>=n))continue;
 let x,z,ang,task,l=false,h=0;
 if(k===5){[x,z,ang]=banquetSeat(i);task='eat'}
 else if(k===6&&i<30){let j=i%5,row=floor(i/5);
 x=-6.31+(j-2)*.769+.052*sin(2.4*t+i);z=-9.88+row*1.355+.13*sin(i*1.42)+.056*cos(2*t+i);
 ang=PI+.53*sin(i*1.86)+.26*sin(2.33*t+i);task='dance';h=.038}
 else if(k===7&&i<12){l=true;x=1.96-1.91*floor(i/2)+.09*sin(i*3.1);z=i%2?-5.11:-4.03;ang=(i%2?.28:PI-.25)+.095*cos(i+t);task='sip'}
 else{let j=i-(k===7?12:30),g=floor(j/5),s=j%5,b=TAU*s/(g===6?3:5)+g*1.67;
 [x,z]=cocktails[g];x+=.815*sin(b);z+=.815*cos(b);ang=b+PI+.17*cos(j);task='sip'}
 a.push({pos:l?lower(x,z):hotel(x,z,h),yaw:(l?.29:hotelA)+ang,task,phase:0})
 }return a
}
const gilt=0xc89957,oss=0xf2e5cf,ebony=0x251e20;
function consoleSet(){
 let black=0x1e1b1b;
 box(0,.485,0,2.14,.91,.72,0x684232,4);
 for(let i=-20;i<=20;i++)box(i*.051,.49,.369,.03,.84,.042,0xb58257,4);
 box(0,.925,0,2.27,.089,.833,0xbd9671,4);box(0,.858,.396,2.123,.023,.018,cream,9);box(0,.071,.396,2.123,.018,.022,cream,9);
 box(0,1.006,-.065,1.36,.091,.519,black);
 for(let s of [-1,1]){
 let x=.418*s;
 cyl(x,1.052,-.057,.195,.027,0x958882,24);cyl(x,1.08,-.057,.18,.012,black,24);cyl(x,1.092,-.057,.071,.007,0xceb17b,12);
 for(let j=0;j<4;j++)box(x+(j-1.5)*.065,1.06,-.285,.051,.011,.029,j%2?0xaa5736:cream,j===2?9:0);
 let u=1.58*s;
 cyl(u,0,0,.276,.052,iron,14);cyl(u,.05,0,.031,1.15,black);box(u,1.59,0,.51,.88,.422,black);
 for(let [y,r] of [[1.433,.2],[1.84,.103]]){line([u,y,.21],[u,y,.225],r,0x605852,18);line([u,y,.226],[u,y,.234],r*.91,0x332c28,18);line([u,y,.235],[u,y,.25],r*.44,black,16)}
 box(u,1.205,.219,.066,.013,.012,gilt,9);
 }
 for(let i=-2;i<=2;i++){let x=i*.076;box(x,1.053,-.16,.009,.009,.196,0xb8a789);box(x,1.069,-.161+.066*cos(i*2),.045,.027,.028,sand);
 for(let j=0;j<3;j++)cyl(x,1.049,.011+.058*j,.018,.036,0x847267,6)}
 box(.851,1.011,.019,.327,.08,.28,iron);
 box(.851,1.168,.147,.366,.247,.019,0x423e3e);box(.851,1.167,.16,.054,.04,.008,cream,9);
 cyl(-.849,.969,.044,.096,.156,0xb98159,12,0,.058);spray(-.847,1.13,.061,.16,9)
}
function spray(x,y,z,r,n){
 for(let i=0;i<n;i++){
 let a=i*2.39,l=rr(.41,1.32)*r,b=rr(.23,1)*r,dx=sin(a)*l,dz=cos(a)*l;
 let X=x+dx,Z=z+dz,Y=y+b,h=rr(.033,.064);
 let tip=pt(X,Y,Z),base=pt(x,y-.05,z),mid=pt(X-.42*dx,Y-.4*b+.037,Z-.42*dz);
 for(let s of [-1,1])tri(base,pt(x+dx*.6+.04*s*cos(a),y+b*.69-.03,z+dz*.6-.04*s*sin(a)),tip,pick([0x566343,0x839062,0x485237,0x91a36b]));
 if(i%3!==0){let color=pick([0xe5efdb,0xa9c586,0xfffdfb,0xfafdfb,0x86add8]);
 line([X-.31*dx,Y-h,Z-.31*dz],[X,Y,Z],h*.39,color,6,0,h);
 cyl(X,Y,Z,h*.94,.032,color,6,0,h*.53);
 cyl(X,Y+.032,Z,h*.43,.01,0xf4cb8a,5)}
 }
}
function supperTop(cz){
 let X=longX;
 box(X,.409,cz,1.18,.755,8.58,0xfff5e1,7);
 box(X,.793,cz,.385,.012,8.592,0x909f89,7);
 for(let s of [-1,1]){
 for(let j=0;j<75;j++){let z=cz-4.29+j*.1144,dx=sin(j*3.14/2)*.032;
 quad(pt(X+s*.591,.785,z),pt(X+s*.591,.785,z+.1144),pt(X+s*(.622+.025*cos(j*1.51)),.049,z+.1144),pt(X+s*(.622+.025*cos((j-1)*1.51)),.049,z),oss,7)}
 }
 for(let j=0;j<11;j++){
 let z=cz+(j-5)*.78;
 spray(X,.841,z,.16,10);
 for(let s of [-1,1]){
 let u=X+s*.034,v=z+s*.27,h=.131+.16*(.5+.5*cos(j*1.71+s*2));
 cyl(u,.801,v,.043,h,0xf3dbba,8);cyl(u,.802+h,v,.019,.062,cream,6,9,.001)}
 }
}
function placeSetting(i){
 let [x,z,a]=banquetSeat(i);seat(x,z,a,0xae764b);
 frame(x,0,z,a,()=>{
 cyl(0,.79,.492,.166,.012,gilt,16);
 cyl(0,.802,.492,.148,.014,0xfff7ea,16,0,.156);
 box(0,.829,.502,.102,.016,.226,0x788365,7);box(0,.841,.492,.118,.007,.036,gilt);
 for(let s of [-1,1])box(s*.204,.804,.497,.019,.011,.202,gilt);
 cyl(.214,.798,.644,.008,.102,0xfbe5c2,5);
 cyl(.214,.895,.644,.019,.078,0xdeac6f,8,0,.039);
 })
}
function bulbs(a,b,sag,n){
 let prev=a;
 for(let j=1;j<=n;j++){let p=lerp(a,b,j/n);p[1]-=sag*sin(j*PI/n);
 line(prev,p,.0075,beam,4);prev=p;
 let [x,y,z]=p;cyl(x,y-.056,z,.018,.058,iron,4);cyl(x,y-.14,z,.045,.086,cream,7,9,.028)}
}
function pendant(x,y,z){
 line([x,3.76,z],[x,y+.16,z],.012,beam,5);
 cyl(x,y-.22,z,.151,.426,cream,14,9,.11);
 for(let j=0;j<18;j++){let a=j*TAU/18,u=sin(a),v=cos(a);
 let p=[x+u*.44,y-.16,z+v*.44];
 line([x+u*.114,y+.295,z+v*.114],p,.018,gilt,4);line(p,[x+u*.269,y-.326,z+v*.269],.017,0x986039,4)}
 for(let [r,d] of [[.45,-.151],[.27,-.32],[.112,.293]])cyl(x,y+d,z,r,.038,0xc58b4b,18);
}
function pergola(center,dinner){
 let a=longX-1.49,b=longX+1.49,y=3.79,r=4.26;
 for(let x of [a,b])for(let s of [-1,1]){
 let z=center+s*r;cyl(x,.012,z,.036,y,0x825c40,8);cyl(x,0,z,.205,.117,0x92755b);
 if(dinner){for(let j=0;j<4;j++)spray(x,.18+j*.24,z,.287-j*.028,12);spray(x,3.55,z,.275,13)}
 }
 for(let s of [-1,1]){
 let z=center+r*s;line([a,y,z],[b,y,z],.032,wood);bulbs([a,y,z],[b,y,z],.26,9)}
 for(let j=0;j<5;j++){
 let x=a+(b-a)*j/4;bulbs([x,y,center-r],[x,y,center+r],j===2?0:.295+.12*(j%2),22)
 }
 if(!dinner)return;
 for(let j=0;j<3;j++)pendant(longX,2.89+.093*(j%2),center+(j-1)*2.85);
 for(let j=0;j<6;j++){
 let z=center+(j-2.5)*1.417;
 const wave=(u,v)=>pt(a+u*(b-a),3.849-.353*sin(PI*u)+.054*sin(v*PI*6+u*2.55+j)+.024*v,z+(v-.5)*.831+.166*cos(u*5+j));
 for(let k=0;k<17;k++)for(let m=0;m<8;m++){
 let u=k/17,t=(k+1)/17,v=m/8,w=(m+1)/8;
 quad(wave(u,v),wave(t,v),wave(t,w),wave(u,w),0xffead0,7)}
 }
}
function poolDecor(k){
 let old=seed;seed=9301;
 frame(3,H,0,hotelA,()=>{
 if(k!==7)frame(-6.42,0,-13.25,0,consoleSet);
 if(k===5){
 for(let z of [-5.89,5.89]){supperTop(z);pergola(z,true)}
 for(let i=0;i<45;i++)placeSetting(i)
 }else{
 if(k===6){box(-6.31,.018,-6.44,4,.036,8.4,0xb78862,17);
 for(let j=-5;j<=5;j++)box(-6.31+j*.362,.037,-6.44,.007,.002,8.395,0x84604b);
 for(let s of [-1,1]){let x=-6.31+s*2.04;for(let z of [-11.2,-2.16])cyl(x,0,z,.034,3.7,beam,7);
 bulbs([x,3.68,-11.2],[x,3.68,-2.16],.51,22)}
 for(let j=0;j<6;j++){let z=-11.2+9.04*j/5;bulbs([-8.35,3.68,z],[-4.27,3.68,z],.51,13)}
 }
 for(let [x,z] of cocktails.slice(0,k===6?3:7)){
 cyl(x,0,z,.284,.048,wood);cyl(x,0,z,.041,1.05,gilt);cyl(x,1.045,z,.382,.047,cream,16);spray(x,1.14,z,.129,11)}
 }
 });
 if(k===7)frame(...bio,.29,()=>{frame(5.1,0,-3.85,-PI/2,consoleSet);
 for(let x of [-8.52,-1.47,6.3])cyl(x,0,-5.7,.044,3.2,wood);
 for(let [x,u] of [[-8.52,-1.47],[-1.47,6.3]])bulbs([x,3.2,-5.7],[u,3.2,-5.7],.42,17)});
 seed=old
}

let terracePoint=(i,x,y,z)=>plus(rooms[i].slice(0,3),rot(x,y,z,rooms[i][3]));
track.push(
 ['Cliffside morning','Hotel · infinity edge',hotel(-7.15,7.98,1.67),hotel(-10.835,-3.37,.759),[65,70,63,58,130],'Follow the curve of the terrace to the sunbeds. The water mirrors the buildings, sky and furniture as you move.',1.69],
 ['A quiet swim','Hotel · lower pool',lower(8.67,-3.18,1.48),lower(-4.83,1.29,.87),[64,128,129,136],'The lower deck looks out past the curve of the water towards the rocky coast. The position and size of the inlet are approximate.',1.77],
 ['On the veranda','Hotel · suite',terracePoint(3,.535,1.505,4.82),terracePoint(3,-1.36,1.125,1.02),[56,96,60,37,42],'A private terrace with woven seating and an outdoor dining table. The openings show reference photographs of the suites.',1.54],
 ['Fílema by day','Hotel · dining room',hotel(2.73,3.385,1.49),hotel(-.84,11.44,1.283),[73,137,77,75],'Compare the dining room in its everyday arrangement with the proposed dinner for 45.',1.67],
 ['Under the pergola','Hotel · entrance',hotel(8.64,.11,1.63),hotel(-5.1,-.38,1.34),[62,13,28,69],'The entrance axis runs through the two wings to the terrace and water.',1.78],
 ['The headland','Hotel · villa',plus(villa.slice(0,3),rot(6.6,1.54,4.36,villa[3])),plus(villa.slice(0,3),rot(-3.87,.94,6.43,villa[3])),[39,42,104,141],'The private villa terrace looks along the cliff. Its pool dimensions and furnishings are estimates.',1.73],
 ['Over the curve','Hotel · upper pool',hotel(-9.45,-8.4,1.38),hotel(-11.97,-.66,.57),[63,70,65,58],'The reverse angle from near the sunbeds. Use the light control to change the sun position.',1.85]
);


// White dinner jacket. The forward axis in the character rig is local +Z.
const tuxLetters=[
 [[[0,0],[0,1],[.51,1],[.8,.78],[.8,.21],[.51,0],[0,0]]],
 [[[0,0],[0,1],[.45,.38],[.9,1],[.9,0]]],
 [[[0,1],[.39,.53],[.79,1]],[[.39,.53],[.39,0]]],
 [[[0,1],[.79,1]],[[.4,1],[.4,0]]],
 [[[0,0],[0,1],[.59,1],[.76,.86],[.76,.63],[.59,.48],[0,.48]],[[.4,.48],[.8,0]]],
 [[[0,.2],[0,.8],[.2,1],[.61,1],[.81,.8],[.81,.2],[.61,0],[.2,0],[0,.2]]]
];
function tailor(kit){
 const {point,hip,r,sh,h,head,zh,turn,hX,phase,sw,t,lean,egg,loft,bone,sc}=kit;
 let ink=0x100f16, white=0xfffaeb,gold=0xfacf77;
 const polygon=(a,b,c,k=ink)=>tri(point(...a),point(...b),point(...c),k,50);
 // Silk lapels and bow tie
 for(const s of [-1,1]){
  const a=[r+s*.062,sh+.025,.105],b=[r+s*.168,sh-.039,.108],c=[r+s*.117,sh-.062,.126],d=[r,sh-.223,.163],e=[r+s*.16,sh-.066,.108];
  polygon(a,b,c);polygon(a,c,d);polygon(c,e,d);
  polygon([r,sh-.006,.147],[r+s*.066,sh+.027,.133],[r+s*.059,sh-.031,.139]);
  egg(r+s*.044,sh-.004,.14,.026,.027,.014,ink,10);
 }
 egg(r,sh-.005,.151,.02,.018,.012,ink,10);
 for(let j=0;j<2;j++)egg(hip,h+.076*j+.026,.155,.009,.009,.008,ink,6);
 // Embroidered DMYTRO band across the jacket
 const textY=h+.243;
 const panel=(x,y)=>point(r*.89+x,textY+y,.174-.47*x*x);
 const pad=(w,v,m,k)=>{for(let j=0;j<12;j++){
  const a=-w+2*w*j/12,b=a+2*w/12,padPt=(x,y)=>plus(panel(x,y),rot(0,0,m,kit.yaw));
  quad(padPt(a,-v),padPt(b,-v),padPt(b,v),padPt(a,v),k,50)
 }};
 pad(.106,.030,-.001,0x768678);pad(.104,.028,.001,white);
 for(let j=0;j<6;j++){
  const P=([x,y])=>[r*.89+(j-2.5)*.032+(x-.4)*.026,textY+(y-.5)*.034,.181-.47*((j-2.5)*.032+(x-.4)*.026)**2];
  for(let strip of tuxLetters[j]){
   for(let i=1;i<strip.length;i++){
    let a=P(strip[i-1]),b=P(strip[i]),s=.0031/distance2(a,b),u=(a[1]-b[1])*s,v=(b[0]-a[0])*s;
    let end=(q,x,y)=>point(q[0]+u*x+v*y,q[1]+v*x-u*y,q[2]);
    quad(end(a,-1,-.77),end(b,-1,.77),end(b,1,.77),end(a,1,-.77),ink,50)
   }
  }
 }
 function distance2(a,b){return hypot(b[0]-a[0],b[1]-a[1])}
 // Rounded tortoiseshell sunglasses + dark swept hair
 const face=(x,y,z)=>[hX+x*cos(turn)+z*sin(turn),head+y,zh+z*cos(turn)-x*sin(turn)];
 for(let s of [-1,1]){
  const mid=face(.047*s,.003,.111);
  egg(...mid,.046,.033,.014,0x15141a,12);
  bone(face(.092*s,.014,.112),face(.107*s,.01,-.007),.004,.003,ink);
  bone(face(.019*s,.022,.126),face(.053*s,.026,.122),.002,.002,0xbfb8a6);
  egg(hX+s*.091,head+.029,zh-.019,.023,.055,.073,0x271c1a,10)
 }
 bone(face(-.012,.013,.124),face(.012,.013,.124),.005,.005,ink);
 egg(hX-.017,head+.112,zh+.045,.097,.056,.076,0x271c1a,12);
 egg(hX+.047,head+.093,zh+.036,.055,.054,.084,0x302019,12);
 egg(hX+.005,head-.071,zh+.112,.028,.004,.006,0xfffcf4,8);

 // Continuous trouser front, gently eased through the rise.
 const walkPull=.003*cos(phase*2);
 loft(0x15141b,[[hip,h-.207,.037,.048,.022],[hip,h-.18,.028,.105,.083],[hip,h-.145,.014,.139,.111+walkPull],[hip,h-.105,.008,.156,.121],[hip,h-.046,0,.154,.118]],14);
 // Fine ivory and blue buttonhole.
 bone([r+.142,sh-.131,.122],[r+.161,sh-.037,.141],.004,.003,0x647550);
 egg(r+.153,sh-.058,.142,.019,.023,.014,0x7d9773);
 for(let i=0;i<5;i++)egg(r+.143+.013*cos(i*1.257),sh-.064+.013*sin(i*1.257),.157,.013,.012,.008,0xFFFFF8,8);
 egg(r+.143,sh-.065,.166,.0085,.009,.006,0x76acd3,8)
}
let cameoTime=0;
function newlyweds(k,t){
 const beat=t*TAU*(126/60),party=k===4||k===6||k===7;
 let pos,yaw,task=party?'dance':'stand',phase=beat*.5,space=party?.414:.363;
 if(k===2){
  let u=cl((t-.35)/8.1),f=.08;
  const walking=(u<f?u*u/(2*f):u>1-f?1-f-(1-u)*(1-u)/(2*f):u-f/2)/(1-f);
  if(u>0&&u<1)task='walk';
  phase=TAU*6*walking;
  pos=chapel(0,2.16+5.10*walking,.044);yaw=ca;
 }else if(k===0){pos=chapel(0,2.10,.044);yaw=ca;space=.325}
 else if(k===1){pos=hotel(-6.48,12.76);yaw=hotelA+.10}
 else if(k===3){pos=hotel(.58,5.51);yaw=hotelA+PI}
 else if(k===4){pos=hotel(-.53,-5.51,.025);yaw=hotelA}
 else if(k===5){pos=hotel(-6.48,.24);yaw=hotelA+.13}
 else if(k===6){pos=hotel(-6.35,-11.35,.037);yaw=hotelA+PI}
 else {pos=lower(3.35,-4.06);yaw=.29-1.6}
 const where=(x,y,z)=>plus(pos,rot(x,y,z,yaw));
 const hand=where(0,.944+.028*sin(phase)+.013*sin(t*2),.177);
 function partner(side){
  const at=where(space*side,0,.018*side),ang=yaw-side*(party?.16+.16*sin(.5*beat):.056+.014*cos(1.05*t));
  const contact=party?null:mul(rot(...sub(hand,at),-ang),1/(side===1?1.005:1.062));
  return {pos:at,yaw:ang,task,phase,contact}
 }
 return {middle:pos,groom:partner(-1),bride:partner(1)}
}

// A separately rigged adult bride with a bias-cut satin gown and swept train.
// Local Y is height, +Z is the front. Both wrists use the couple's shared hand target.
function brideAt({person,point,bone,egg,loft,t,phase,walk,dance}){
 const skin=0xf2bc9e,rose=0xb65a52,cream=0xfffefa,pearl=0xfff9ea,gold=0xd7b163,hair=0xe7be79;
 const stride=walk?sin(phase):0,dip=dance?-.035+.026*sin(phase*2):.009*cos(phase*2)*Number(walk);
 const waist=1.078+dip,shoulder=1.402+dip,hip=.016*stride+.008*sin(1.7*t)+(dance?.065*cos(phase):0);
 const body=hip+.011*sin(1.77*t),lean=dance?.018*sin(phase):0,chin=1.465+dip+.003*cos(1.5*t);
 function ribbon(A,B,k){for(let j=1;j<A.length;j++)quad(point(...A[j-1]),point(...A[j]),point(...B[j]),point(...B[j-1]),k,62)}
 function cord(list,r,k){for(let j=1;j<list.length;j++){let v=list[j-1],w=list[j];bone(v,w,r,r,k)}}
 // Satin panels with long vertical folds. Extra volume and fabric trail behind the hem.
 let rows=[],N=68;
 const levels=[[.006,.388,.387,.65,.052],[.036,.385,.381,.60,.05],[.093,.372,.344,.42,.045],[.224,.335,.283,.216,.041],[.414,.28,.234,.118,.032],[.664,.207,.185,.054,.018],[.832,.184,.146,.021,.009],[.943,.174,.132,.007,.004],[1.023,.141,.113,0,.002],[1.078,.124,.103,0,.001]];
 for(let [y,rx,rz,train,fold] of levels){
  const u=y/1.078,row=[],rear=(dance?.14:1)*train;
  for(let j=0;j<N;j++){
   let a=j*TAU/N,front=cos(a),back=max(0,-front),q=a+.059*(1-u)*sin(phase+.2)+.052*u;
   const dr=fold*(.56*cos(11*q)+.23*sin(17*q+.3)+.21*cos(7*q+.54));
   const x=hip*u+sin(a)*(rx+dr+rear*.10*back)+.029*stride*(1-u);
   let z=front*(rz+dr)-rear*back**2+.045*stride*sin(2*a)*(1-u)+.006*u;
   let h=y+u*dip+(1-u)*(.002+.006*abs(sin(q*5.5))+.034*max(0,front)*abs(stride));
   row.push(point(x,h,z))
  }rows.push(row)
 }
 const normals=rows.map((row,i)=>row.map((v,j)=>unit(cross(sub(row[(j+1)%N],row[(j+N-1)%N]),sub(rows[min(i+1,rows.length-1)][j],rows[max(0,i-1)][j])))));
 function fabric(i,j,k,l,m,n,c){
  tri(rows[i][j],rows[k][l],rows[m][n],c,62,normals[i][j]);
  buf.set(normals[k][l],len-17);buf.set(normals[m][n],len-7)
 }
 for(let i=1;i<rows.length;i++)for(let j=0;j<N;j++){
  const n=(j+1)%N,c=i===1?0xf0eee4:0xf9fafb;
  fabric(i-1,j,i-1,n,i,n,c);fabric(i-1,j,i,n,i,j,c)
 }
 // Fitted ivory bodice, off-shoulder silk drape and gathered pleats.
 loft(skin,[[body,shoulder-.182,.006,.136,.092],[body,shoulder-.058,0,.16,.098],[body,shoulder,.001,.151,.078],[body,shoulder+.029,.004,.083,.061],[body,shoulder+.055,.009,.054,.053],[body,chin+.051,.016,.052,.054]],14);
 loft(cream,[[hip,waist-.043,0,.147,.122],[hip,waist,.004,.126,.112],[body,waist+.086,.009,.141,.12],[body,shoulder-.151,.02,.168,.126],[body,shoulder-.094,.02,.165,.122],[body,shoulder-.066,.014,.152,.094],[body,shoulder-.063,.01,.139,.085]],14);
 for(let m=0;m<3;m++){
  let top=[],bot=[];
  for(let i=0;i<=30;i++){
   let q=i/30,a=2.92*q-1.46;
   let x=body+(.165+.04*(1-m/2))*sin(a),z=.031+.133*cos(a)-.014*m;
   let y=shoulder-.092+.022*sin(a*1.9)-m*.056+.01*cos(4*a);
   top.push([x,y,z]);bot.push([x,y-.068,z-.011+.003*m])
  }
  ribbon(top,bot,[0xfffef9,0xf5f6f7,0xf3f4f4][m]);cord(top,.003,pearl);
 }
 loft(0xe4e5e2,[[hip,waist-.009,.005,.134,.119],[hip,waist+.011,.005,.133,.119]],14);
 for(let i=-6;i<=6;i++){let a=i*.188;egg(hip+.131*sin(a),waist,.005+.121*cos(a),.007,.007,.007,pearl,6)}
 // Pearl necklace and drop.
 for(let i=-11;i<=11;i++){
  const a=i*.125;egg(body+.091*sin(a),shoulder+.017-.052*cos(a),.013+.089*cos(a),.0056,.0057,.0058,pearl,6)
 }
 egg(body,shoulder-.044,.106,.0075,.012,.008,0xeaf3fa,8);
 // A low chignon, champagne highlights and loose face-framing strands.
 const cx=body+lean,cy=chin+.123,cz=.033;
 const turn=-.023+.063*sin(t*1.15)-.126*sm(.36,.97,sin(.69*t-1.73));
 const face=(x,y,z)=>[cx+x*cos(turn)+z*sin(turn),cy+y,cz+z*cos(turn)-x*sin(turn)];
 const gem=(x,y,z,w,h,d,c,n=8)=>egg(...face(x,y,z),w,h,d,c,n);
 let section=[[-.125,.03,.044,.042],[-.117,.027,.059,.062],[-.084,.018,.078,.084],[-.049,.011,.094,.099],[-.021,.001,.103,.112],[.029,0,.102,.111],[.078,-.004,.095,.105],[.121,-.01,.066,.076],[.135,-.015,.043,.045]];
 loft(skin,section.map(([y,z,rx,rz])=>[cx,cy+y,cz+z,rx,rz]),14);
 gem(0,.042,-.053,.116,.13,.106,0xc49754,14);
 // A side part and tapered, swept-back waves.
 let capRows=[];
 for(let i=0;i<=11;i++){
  const band=[],v=i/11;
  for(let j=0;j<=42;j++){
   let a=TAU*j/42,side=sin(a),z=cos(a),distance=Math.acos(cl(cos(a+.235),-1,1));
   const ridge=.0038*cos(19*a+.7*v);
   let from=1.48-.51*z-.126*exp(-distance*distance*23)+.032*sin(a*5),theta=mix(from,.003,v);
   const vol=sin(theta)*(.126+ridge+.008*sin(3.14*v)), x=vol*side-.012*v;
   band.push(face(x,.010+.172*cos(theta)+.014*side*sin(3.14*v),vol*z-.018*v))
  }
  if(i)ribbon(capRows[i-1],band,[0xd3a451,0xf0cd88,0xecc47e,0xe6bc75,0xe4b970,0xe3b976,0xe7bd7d,0xe8c482,0xe9c889,0xdfb66f,0xecc37a][i-1]);capRows.push(band)
 }
 gem(.003,-.062,-.143,.107,.079,.081,0xc7964c,12);
 for(let j=0;j<7;j++){
  let a=j*TAU/7;
  gem(.057*sin(a),-.065+.043*cos(a),-.164,.051,.035,.057,[0xd2a257,0xeac079,0xe0b363][j%3])
 }
 for(let side of [-1,1]){
  const s=side;
  gem(.1*s,-.022,0,.014,.028,.018,skin);
  gem(.107*s,-.049,.018,.008,.009,.008,gold);
  gem(.111*s,-.067,.02,.009,.015,.009,pearl);
  gem(s*.095,.038,-.012,.025,.091,.077,hair,10);
  // Swept wisps following the hairline, with a loose strand on either side.
  for(let j=0;j<3;j++){
   const path=[];
   for(let i=0;i<=15;i++){
    let u=i/15,a=-.226+s*u*1.67;
    let x=.122*sin(a),h=.118-.10*u+.011*j+.014*sin(3.14*u);
    path.push(face(x,h,(.116-j*.005)*cos(a)-.01*u))
   }
   cord(path,j===0?.008:.009,[0xe2b672,0xf7d590,0xf5cd82][j])
  }
  let strand=[];
  for(let i=0;i<=14;i++){
   let f=i/14;
   strand.push(face(s*(.087+.021*sin(f*8)+.023*f),.067-f*.21,.074-.035*f+.011*sin(f*6+phase*.18)))
  }cord(strand,.0068,0xefc476);
  // Soft arched brows, dark upper lids and clear blue irises with catchlights.
  let eye=s*.043,blink=.12+.88*sm(0,.009,1-cos((t+.26)*1.61));
  let eyebrow=[face(s*.015,.029,.112),face(s*.042,.038,.105),face(s*.058,.037,.095),face(s*.074,.029,.082)];
  cord(eyebrow,.0038,0x96602e);
  gem(eye,.002,.104,.024,.012*blink,.0085,0xfffdfb,12);
  gem(eye-.002*s,.002,.111,.0119,.0124*blink,.0045,0x133b60,12);
  gem(eye-.002*s,.002,.115,.0099,.0107*blink,.0027,0x38aff4,12);
  gem(eye-.002*s,.003,.117,.0056,.007*blink,.002,0x132937,10);
  if(blink>.5)gem(eye-.005,.007,.119,.003,.0029,.0019,0xffffff,7);
  cord([face(s*.018,.002,.111),face(s*.033,.013*blink,.114),face(s*.05,.013*blink,.111),face(s*.066,.006*blink,.099),face(s*.072,.01*blink,.095)],.0026,0x49332b);
 }
 gem(0,-.021,.107,.012,.024,.012,skin,10);gem(0,-.034,.112,.014,.01,.011,skin,10);
 gem(0,-.067,.103,.024,.008,.006,0xd27670,12);
 cord([face(-.031,-.059,.098),face(-.014,-.064,.108),face(0,-.065,.11),face(.014,-.064,.108),face(.031,-.059,.098)],.0028,rose);
 // Pearls and a light tulle fall behind the chignon.
 for(let j=-9;j<=9;j++){
  let a=j*.154;
  gem(.116*sin(a),.091+.083*cos(a),.049*cos(a),.006,.007+(.003*(j%3===0)),.006,pearl,6)
 }
 if(!dance){
  let last;
  for(let i=0;i<9;i++){
   let v=i/8,row=[];
   for(let j=0;j<=24;j++){
    let u=(j-12)/12;
    row.push([cx+u*(.084+.155*v)+.033*v*sin(t*1.92+2*v),cy-.021-.799*v+.09*v*u*u,-.12-.108*v-.033*cos(u*18)*v-.014*sin(3*v+t)])
   }if(last)ribbon(last,row,0xeef3f4);last=row
  }cord(last,.004,0xfefdfa)
 }
 for(let s of [-1,1]){
  let upper=[body+s*.158,shoulder-.039,0],el=[body+s*.214,shoulder-.274,.048];
  let hand=s<0&&person.contact?person.contact:[body+.157,waist+.02+.022*sin(phase),.267];
  if(dance){
    el=[body+s*.295,shoulder-.095+.076*cos(phase+.72*s),.052];
    hand=[body+s*.30+.082*sin(phase),el[1]+.23+.065*sin(phase*2),.12]
  }
  if(s<0&&!dance)el=[body-.218,shoulder-.28,.043];
  bone(upper,el,.053,.036,skin);egg(...el,.036,.038,.035,skin);
  bone(el,hand,.038,.023,skin);egg(...hand,.034,.048,.03,skin,8);
  let cuff=lerp(upper,el,.215),hem=lerp(upper,el,.486);
  egg(...upper,.051,.048,.053,skin,10);
  bone(cuff,hem,.058,.06,0xfffefa);bone(lerp(upper,el,.35),hem,.061,.053,0xf4f3f0);
  bone(lerp(el,hand,.81),lerp(el,hand,.85),.03,.03,0xebcf95);
  if(s===1&&!dance)bridalPosy(hand,egg,bone)
 }
}
function bridalPosy(hand,egg,bone){
 const at=(x,y,z)=>plus(hand,[x,y,z]),base=at(-.04,-.102,-.019);
 for(let i=0;i<10;i++){
  const a=2.4*i,r=i<4?.053:.104;
  let mid=at(.058+cos(a)*r,.146+sin(a)*r*.69,.087+(i<4?.066:0));
  bone(base,mid,.005,.003,0x556749);
  let bud=plus(mid,[cos(a)*.031,sin(a)*.04,-.018]);egg(...bud,.042,.061,.026,i%3?0x718b69:0x91a782,7);
  let k=i===2||i===8?0x8db7e2:i%3===0?0xd4e1b4:0xfffffb;
  for(let j=0;j<5;j++)egg(...plus(mid,[.023*sin(j*TAU/5),.024*cos(j*TAU/5),.016]),.024,.022,.021,k,7);
  egg(...plus(mid,[0,0,.039]),.015,.014,.01,i%4?0xf8efcd:0x5f7857,7)
 }
 bone(at(-.038,-.096,-.019),at(-.01,-.031,0),.024,.023,0xd7e6ea)
}

// Galyna • vessel local frame (metres), +z forward, calm water at 0.
function yachtHull(){
 const oldSeed=seed;seed=159256;
 const white=0xfff9ed,pearl=0xefe9db,mist=0xd6d2c8,bronze=0xb88951,gold=0xd3ac68,deck=0xc08d60,teak=0x96643e,
       night=0x162734,glassBlue=0x14303e,ebony=0x11232a,steel=0x9ca9aa,seafoam=0x91afac,tan=0xe7d0ac;
 const q=(a,b,c,d,k,m=0)=>quad(pt(...a),pt(...b),pt(...c),pt(...d),k,m);
 const t=(a,b,c,k,m=0)=>tri(pt(...a),pt(...b),pt(...c),k,m);
 const cable=(a,b,r=.021,k=steel,m=56,n=4)=>line(a,b,r,k,n,m);
 const seq=(n,start,end)=>Array.from({length:n+1},(_,i)=>mix(start,end,i/n));
 const tube=(path,r,k,m=56,n=4)=>{for(let i=1;i<path.length;i++)cable(path[i-1],path[i],r,k,m,n)};
 function railing(path,h=.93,rail=.033){
  tube(path.map(([x,y,z])=>[x,y+h,z]),rail,teak,57);
  for(let n of [.35,.68])tube(path.map(([x,y,z])=>[x,y+h*n,z]),.012,steel);
  for(let [x,y,z] of path)cable([x,y,z],[x,y+h,z],.021,steel)
 }
 function rounded(x,y,z,w,l,r){const p=[];for(let i=0;i<4;i++){
   let ox=(i>1?-1:1)*(w*.5-r),oz=(i==0||i==3?-1:1)*(l*.5-r);
   for(let j=0;j<=4;j++){let a=PI*.5*(i+j*.25);p.push([x+ox+r*sin(a),y,z+oz-r*cos(a)])}
 }return p}
 function join(a,b,c,m){
  for(let i=0;i<a.length;i++){let j=(i+1)%a.length;q(a[i],a[j],b[j],b[i],c,m)}
 }
 function fill(a,cen,c,m){for(let i=0;i<a.length;i++)t(cen,a[i],a[(i+1)%a.length],c,m)}
 function slab(x,y,z,w,l,r,h,c,m=57,top=c,mat=m){
  r=min(r,w*.485,l*.485);
  let u=rounded(x,y,z,w,l,r),v=rounded(x,y+h,z,w,l,r);
  join(u,v,c,m);fill(v,[x,y+h,z],top,mat);fill(u,[x,y,z],col(c,.78),m)
 }
 function seatPad(x,y,z,w,d,k=white){
  let r=min(w,d)*.155;
  let a=rounded(x,y,z,w,d,r),b=rounded(x,y+.159,z,w,d,r),c=rounded(x,y+.196,z,w-.071,d-.071,r);
  join(a,b,k,8);join(b,c,k,8);fill(c,[x,y+.226,z],k,8)
 }
 function couch(x,y,z,w,d,dir){
  slab(x,y,z,w,d,.19,.28,teak,4);seatPad(x,y+.28,z,w-.03,d-.03,white);
  let edge=z+dir*(d*.5-.088);
  slab(x,y+.28,edge,w,.225,.113,.407,tan,8);
  for(let s of [-1,1])box(x+s*(w*.5-.43),y+.627,edge-dir*.194,.525,.397,.296,s<0?seafoam:tan,8,s*.124)
 }
 // Sections follow a warped waterline and projecting stem.
 function shell(s,z,y,inc=0){
  let f=cl(pow(max(0,(z-1.6)/20.2),2.72));
  let w=4.72-.8*sm(-11,-20,z)-.114*sm(4,-9,z)-4.679*f;
  w=w*(1-.067*pow(max(0,(3-y)/3),2))+.075*sin(y*.787)+inc;
  return [s*w,y+.98*f*sm(1,3.54,y),z+.417*(y-.132)*sm(3,21.8,z)-.168*y*sm(-17,-20,z)]
 }
 const stations=[-19.96,-19.58,-19,-18,-16,-14,-11,-8,-4,0,3,6,8,10,12,14,16,17,18,19,20,20.87,21.45,21.8],
       levels=[[-1,night],[.21,night],[.275,gold],[.65,pearl],[1.04,white],[1.5,white],[2.25,white],[2.64,white],[2.725,bronze],[2.805,white]];
 for(let s of [-1,1]){
  const skin=(z,y,off=0)=>shell(s,z,y,off);
  function strip(z,u,y,v,c,m,off=0){
   let a=skin(z,y,off),b=skin(u,y,off),d=skin(z,v,off),e=skin(u,v,off);q(a,b,e,d,c,m)
  }
  for(let j=1;j<stations.length;j++){
   let z=stations[j-1],u=stations[j];
   for(let i=1;i<levels.length;i++){
    let [y0]=levels[i-1],[y1,c]=levels[i];strip(z,u,y0,y1,c,57)
   }
   let a=skin(z,2.805),b=skin(u,2.805);q(a,b,[0,b[1],b[2]],[0,a[1],a[2]],deck,4);
   let h=z=>.38+sm(-17,-19,z)*.4+sm(3,17,z)*.875+.255*sm(-6,-18,z);
   let d=skin(z,2.805+h(z)),e=skin(u,2.805+h(u));
   q(a,b,e,d,white,57);q(d,e,[e[0]-.15*s,e[1],e[2]],[d[0]-.15*s,d[1],d[2]],teak,4);
   let l=[z,u].map(i=>skin(i,2.805+h(i)+.026));
   cable(...l,.041,bronze)
  }
  // Slim bevelled lower windows laid onto the hull, with dark frames.
  const wnd=(z,u,y,h,dy,lean)=>{
   let sub=[z,...stations.filter(a=>a>z&&a<u),u];
   for(let i=1;i<sub.length;i++){
    let k=sub[i-1],v=sub[i],f=r=>y+dy*(r-z)/(u-z);
    let at=(j,t,off)=>skin(j+t*lean,f(j)+h*t,off);
    q(at(k,0,.053),at(v,0,.053),at(v,1,.053),at(k,1,.053),night,57);
    q(at(k,.08,.08),at(v,.08,.08),at(v,.92,.08),at(k,.92,.08),glassBlue,5)
   }
  };
  wnd(-17.7,-13.1,1.05,.678,.07,-.32);wnd(-12.52,-2.62,1.109,.742,0,-.35);
  wnd(-2.01,8.11,1.104,.742,.07,-.33);wnd(8.7,14.31,1.21,.716,.24,-.39);
  for(let z of [-16.6,-14.5,-11,-9,-7,-5,-.5,1.6,3.7,5.8,10,11.9,13.3]){
   let a=skin(z,1.135+.021*max(0,z-5),.095);cable(a,plus(a,[-.004*s,.697,-.329]),.03,ebony,57)
  }
  const railZ=[...seq(13,-18.95,6),...seq(11,7.53,21.7)];
  railing(railZ.map(z=>skin(z,3.153+.31*sm(-13,-20,z)+.87*sm(3,17,z),-.106)),.598,.033);
  for(let j=0;j<4;j++){
   let z=16+j*.52,a=skin(z,2.859,.085);
   cable(a,plus(a,[.04*s,.395,-.159]),.088,night,57,6)
  }
 }
 for(let z of [-19.96,21.8])for(let i=1;i<levels.length;i++){
  const y=levels[i-1][0],h=levels[i][0];
  q(shell(-1,z,y),shell(1,z,y),shell(1,z,h),shell(-1,z,h),levels[i][1],57)
 }
 q(shell(-1,21.8,2.805),shell(1,21.8,2.805),shell(1,21.8,4.315),shell(-1,21.8,4.315),white,57);
 // Broad teak swim platform with recessed joinery and twin stairways.
 slab(0,.307,-21.11,7.94,3.39,.764,.27,pearl,57);
 slab(0,.573,-21.11,7.67,3.19,.695,.058,deck,4);
 for(let i=0;i<9;i++)box(0,.633,-22.32+i*.285,7.34,.009,.015,teak,4);
 for(let s of [-1,1]){
  for(let i=0;i<10;i++){
   let h=.214*(i+1),z=-22.275+i*.235;
   box(3.128*s,.63+h*.5,z,1.16,h,.247,white,57);
   box(3.128*s,.639+h,z-.006,1.174,.043,.249,deck,4)
  }
  let a=[3.804*s,.64,-22.36],b=[3.804*s,2.8,-19.98];tube([a,plus(a,[0,.86,0]),plus(b,[0,.86,0]),b],.042,steel)
 }
 slab(0,1.144,-20.184,4.912,.52,.064,1.37,night);
 box(0,1.814,-20.451,4.62,1.181,.038,glassBlue,5);
 for(let i=-1;i<2;i++)box(i*1.12,1.798,-20.487,.043,1.19,.042,bronze,56);
 slab(0,2.665,-20.139,5.638,.887,.171,.142,pearl,57,deck,4);
 railing(seq(5,-2.554,2.554).map(x=>[x,2.807,-20.458]),.89);
 // Two levels of panoramic glazing with swept structural pillars.
 function cabin(y,a,b,w,h,rake,curve){
  const ring=(u,ex=0)=>{
   let R=rounded(0,y+h*u,(a+b-u*(rake-.86))*.5,w-u*.548+ex*2,b-a-u*(rake+.86),curve);
   return R.map(([x,v,z])=>[x*(1-.112*sm(b-7,b,z)),v,z])
  };
  let last=ring(0);
  for(let [u,c,k] of [[.073,white,57],[.121,bronze,56],[.19,night,57],[.866,glassBlue,5],[.954,night,57],[1,white,57]]){
   let row=ring(u);join(last,row,c,k);last=row
  }
  fill(last,[0,y+h,(a+b)*.5],white,57);
  for(let s of [-1,1]){
   const win=(z,u,e)=>[s*(w*.5-.274*u+e)*(1-.112*sm(b-7,b,z-u*rake)),y+h*u,z-u*rake];
   for(let z of seq(8,a+curve+rake+1.04,b-curve-.32)){
    cable(win(z,.132,.064),win(z,.928,.064),.041,night,57)
   }
   for(let z of [a+curve+.24,b-curve-.5]){
    let vb=(u,l)=>[s*(w*.5-.215*u+.031),y+u*h,z+l+u*(z>0?-rake:1.425)];
    q(vb(.07,-.34),vb(.072,.48),vb(.998,.73),vb(.998,-.1),white,57)
   }
   for(let i=-1;i<=1;i++)cable([i*1.82,y+.38,b-.129],[i*1.48,y+h*.922,b-rake*.91+.016],.053,ebony,57)
  }
 }
 cabin(2.819,-12.52,10.36,7.66,2.445,1.517,1.287);
 cabin(5.701,-8.66,7.75,6.42,2.11,1.396,1.571);
 function cantilever(y,a,b,w,corner){
  const d=(j,h,extra,c,m,k,km)=>slab(0,y+j,(a+b)*.5,w+extra,b-a+extra,corner,h,c,m,k,km);
  d(0,.09,-.52,teak,4);d(.09,.138,-.21,white,57);d(.228,.064,-.09,bronze,56);
  d(.292,.111,0,white,57);d(.403,.039,-.217,deck,4)
 }
 cantilever(5.26,-16.457,10.201,8.632,2.057);
 cantilever(7.809,-12.818,7.791,7.408,2.03);
 for(let s of [-1,1]){
  let tail=[s*3.93,2.879,-17.433],upper=[s*3.893,5.288,-14.434];
  line(tail,upper,.141,white,6,57,.168);
  let a=[s*3.955,5.713,-12.5],b=[s*3.41,7.88,-10.51];
  line(a,b,.124,white,6,57,.158);
  for(let [y,z,x] of [[5.707,-16.166,4.075],[8.249,-12.496,3.464]]){
   railing([...seq(5,0,PI*.5).map(u=>[s*(x-1.892+1.892*sin(u)),y,z+1.896*(1-cos(u))]),...seq(11,z+3.41,y>6?4.69:7.09).map(u=>[x*s,y,u])],.977)
  }
  for(let k=0;k<8;k++)cyl(s*3.981,5.211,-13.5+3*k,.063,.052,0xffbb60,6,9)
 }
 railing(seq(3,-2.182,2.182).map(x=>[x,5.707,-16.166]));
 railing(seq(2,-1.572,1.572).map(x=>[x,8.249,-12.496]));
 // Lounge and boardwalks.
 for(let s of [-1,1]){
  couch(s*1.522,2.805,-18.233,2.804,1.193,-1);
  slab(s*1.39,2.802,-16.637,2.306,1.06,.36,.359,teak,4,white,57);
  couch(s*1.555,5.709,-14.33,2.561,.897,-1);
  slab(s*1.43,5.704,-12.983,1.88,.89,.225,.34,bronze,56,white,57);
  couch(s*1.295,8.257,-10.047,2.204,1.056,-1)
 }
 slab(0,2.816,14.13,5.163,5.6,.56,.655,white,57,teak,4);
 slab(0,3.475,14.063,4.996,5.43,.487,.146,teak,4,deck,4);
 for(let i=-1;i<=1;i++){
  seatPad(i*1.516,3.62,14.848,1.424,2.907,white);
  seatPad(i*1.516,3.818,13.911,1.144,.53,i?tan:seafoam)
 }
 for(let s of [-1,1]){
  cyl(s*.581,2.836,18.632,.327,.377,ebony,9,56);
  cyl(s*.581,3.184,18.632,.396,.124,steel,9,56)
 }
 // Flybridge, ivory floating hardtop, radio domes and mast.
 slab(0,8.262,3.021,5.551,3.07,.597,.877,white,57,teak,4);
 slab(0,9.133,3.092,5.492,2.994,.587,.191,night,57);
 for(let s of [-1,1]){
  seatPad(s*1.186,8.367,-7.711,2.241,2.905,white);
  slab(s*1.186,8.238,-7.711,2.263,2.916,.22,.132,deck,4);
  seatPad(s*1.186,8.56,-8.576,1.775,.581,seafoam);
  for(let j of [-3.28,3.715])line([s*2.568,8.354,j],[s*2.275,10.422,j-.944],.121,night,6,57,.146);
  let mast=(u,l)=>[s*(2.971-u*1.54),8.248+u*3.167,-3.993-u*2.101+l];
  q(mast(0,-.249),mast(0,.313),mast(1,.659),mast(1,-.401),white,57);
  cable(mast(0,-.249),mast(1,-.401),.082,bronze);
  cable(mast(0,.313),mast(1,.659),.087,white,57)
 }
 couch(0,8.266,-2.848,3.919,1.303,-1);
 slab(0,8.238,-.74,2.944,1.442,.367,.531,deck,4,white,57);
 slab(0,10.346,-.388,6.267,11.111,1.637,.133,night,57);
 slab(0,10.47,-.388,6.317,11.22,1.717,.184,white,57);
 slab(0,10.654,-.388,6.122,10.884,1.79,.084,pearl,57);
 slab(0,10.751,-4.536,4.489,1.8,.655,.622,night,57);
 for(let s of [-1,1]){
  archLathe(s*1.657,11.314,-4.617,[[.411,0],[.536,.113],[.542,.724],[.502,.957],[.312,1.111],[.13,1.178],[.018,1.19]],white,16,57);
  cable([s*2.099,11.25,-4.958],[s*2.542,13.084,-5.57],.018,steel)
 }
 cyl(0,11.394,-4.575,.297,1.405,white,9,57,.157);
 slab(0,12.587,-4.635,3.009,.357,.101,.153,white,57);
 cyl(0,12.77,-4.583,.069,1.477,night,6,57,.034);
 cyl(0,14.243,-4.583,.059,.168,white,6,9)


 // Hand-folded silk poppies. Each bloom gets independent petal tilt, 
 // translucency, ruffling and colour. The stems form sculptural sprays.
 const hellebores=[0xbcda8f,0x99bd78,0xc5dea5,0xd3e8b3],ivories=[0xfffdf5,0xfff9e5,0xf5f9ff],
       greens=[0x486648,0x6a8850,0x395744,0x8ca78f],blues=[0x7eaaeb,0x5d88d2];
 function poppy(pos,n,r,k){
  n=unit(n);
  const a=unit(cross(n,abs(n[1])<.97?up:[1,0,0])),b=cross(n,a),base=rr(0,TAU);
  const uv=(rad,ang,v)=>plus(pos,plus(mul(n,r*v),plus(mul(a,r*rad*cos(ang)),mul(b,r*rad*sin(ang)))));
  let count=6,inner=rr(.22,.37);
  for(let i=0;i<count;i++){
   let ang=base+i*TAU/count,sz=rr(.92,1.083)*(i%2?.83:1);
   let lift=rr(.12,.34)+(i%2?.19:.04),ripple=rr(.039,.177);
   let first=uv(.095,ang,0);
   const p=(j,top)=>{
    let v=j/2,u=v*(top?.783:.532),r0=top?sz*(1-.138*v*v):.548*sz;
    return uv(r0,ang+u+(top?.073:0),top?lift+.085*v*v+.124*v+ripple*(j%2?-.381:.563):inner*.29-.128*v)
   };
   const c=col(k,rr(.794,1.123));
   for(let j=-2;j<2;j++){
    t(first,p(j,0),p(j+1,0),col(c,.764),7);
    q(p(j,0),p(j,1),p(j+1,1),p(j+1,0),col(c,j%2?.975:1.021),7)
   }
  }
  let top=uv(0,0,.307);
  for(let j=0;j<10;j++){
   let h=j*TAU/10,rim=uv(.284,h,.209);
   t(top,rim,uv(.284,h+TAU/10,.209),0x334039,8);
   t(rim,uv(.23,h+.064,.285),uv(.21,h-.126,.313),gold,8)
  }
 }
 function bloom(p,facing,r,whitePetal=false,stem=null){
  let k=whitePetal?pick(ivories):rand()<.67?pick(hellebores):pick(blues);
  if(stem)cable(stem,p,.027*r+.009,pick(greens),48);
  poppy(p,facing,r*.8,k)
 }
 function spill(x,y,z,sg,L,h,tint,step,offset=0){
  let stem=u=>[x+sg*.21*cos(u*TAU),y-h*u,z+L*u+offset*sin(PI*u)];
  let prev=[x-sg*.464,y-.14,z];let count=ceil(.71*hypot(h,L)/step)+1;
  for(let i=0;i<count;i++){
   let u=i/(count-1),c=stem(u);cable(prev,c,.052,0x465b42,48);prev=c;
   let ry=.87+.13*cos(3*u),s=i%3===0;
   let f=unit([sg*rr(.66,1),rr(-.36,.63),rr(-.74,.682)]);
   let p=plus(c,[sg*rr(.06,.274),rr(-.216,.256),rr(-.204,.204)]),r=ry*(s?rr(.667,.94):rr(.36,.63));
   bloom(p,f,r,rand()>tint*.45,c);
   if(i%4===0){
    let u=plus(c,[sg*rr(.31,.521),rr(-.591,.52),rr(-.57,.412)]);
    bloom(u,[sg,.686,rr(-.73,.69)],rr(.29,.489),rand()>.48,c)
   }
   for(let j=0;j<4;j++){
    let v=plus(c,[rr(-.329,.347),rr(-.77,.782),rr(-.813,.833)]);
    let m=lerp(c,v,.578),w=mul(unit(cross(sub(c,v),[1,0,.22])),.147);
    q(c,plus(m,w),v,sub(m,w),pick(greens),48)
   }
  }
 }
 for(let s of [-1,1]){
  spill(s*4.159,6.553,-14.38,s,6.671,4.59,.78,.39,1.022);
  spill(s*4.412,4.081,-17.48,s,3.55,.09,.63,.375);
  spill(s*3.761,10.713,-4.613,s,3.928,4.369,.835,.345,.693);
  spill(s*4.51,6.567,4.069,s,5.456,4.799,.815,.324,-.19);
  spill(s*3.371,8.94,-10.71,s,3.919,.845,.87,.378);
  spill(s*4.746,4.356,9.029,s,3.055,.071,.844,.36);
  // Arc of larger flower heads cresting the top canopy.
  for(let j=0;j<11;j++){
   let z=-4.342+j*.753,h=.121+.919*sm(.014,1,cos(j*.579+.318))+rr(-.031,.422);
   let p=[s*rr(2.346,3.093),10.687+h,z+rr(-.192,.18)];
   bloom(p,[s*rr(.061,1),rr(.22,1),rr(-.91,.891)],rr(.41,.899),rand()>.33,[s*2.554,10.684,z])
  }
 }
 for(let [y,z,w] of [[6.524,-16.07,2.77],[4.319,12.69,2.272],[9.004,4.402,2.656]]){
  let d=z<0?-1:1;
  for(let i=0;i<11;i++){
   let x=w*(i-5)/5;
   let u=[x,y+rr(-.11,.63),z+d*rr(-.313,.161)];
   bloom(u,[rr(-.711,.711),rr(.28,1),d*rr(.31,1)],rr(.247,.791),rand()<.69,[x,y-.33,z])
  }
 }
 seed=630166056; // Keep the original wake independent of the flower count.
 // Thin, broken foam curls and a turbulent trail at the waterline.
 for(let s of [-1,1]){
  let tones=[0x92b5bb,0xbed0cd,0x9abdb9,0x69a1aa,0xe5e5d6,0xc0d4cc];
  function foam(x,z,l,w,k){
   let a=[x,.076,z],b=[x+.064*s,.047,z+l],c=[x+w*s,.079,z+.371*l];
   t(a,b,c,k,0)
  }
  for(let i=0;i<255;i++){
   const v=rand(),z=21.53-65*v;
   let x=abs(shell(1,max(-19,z),.13)[0])+.029+.127*(21.53-z);
   let k=pick(tones);let width=(1-v)*rr(.091,.437);
   x-=1.478*sm(14,1,z);x+=rr(-.89,.747)*(.213+v*1.666);
   foam(s*x,z,rr(.289,1.77),width,k)
  }
  for(let i=0;i<366;i++){
   let u=pow(rand(),1.77),z=-21.8-28.28*u;
   let x=1.791+rr(-1.941,1.84)*(1+.63*u)+.56*sin(17*u);
   foam(s*x,z,rr(.173,1.491),(.99-u*.845)*rr(.071,.451),pick(tones))
  }
 }
 seed=oldSeed;
}


// Floor installations and table stems, built in the same metre frames as the site.
// Flexible poppy petals have their own rims, colour washes, and normals. Material 48
// receives light from both sides in the original renderer. Nothing is camera-facing.
function flowerVenue(k){
 const oldSeed=seed;
 // Ivory and white anemones, hellebores, with blue threaded through the smaller stems.
 const silk=[0xfffdf7,0xbad59d,0x709de3,0xf4f8ff,0xfff4dd,0x82b3ef,0xcbdfaa];
 const foliage=[0x476548,0x395746,0x7d996a,0x667f4c,0x8ba98f], ink=0x263937;
 function head(x,y,z,r,az,el,tone,detail=1){
  const center=pt(x,y,z),c=cos(az+angle),s=sin(az+angle),h=cos(el),v=sin(el);
  const ax=[c,0,-s], ay=[-v*s,h,-v*c], n=[h*s,v,h*c];
  const point=(u,w,a)=>[center[0]+r*(u*ax[0]+w*ay[0]+a*n[0]),center[1]+r*(w*h+a*v),center[2]+r*(u*ax[2]+w*ay[2]+a*n[2])];
  // Stagger the petal bases, independently warp each flared outer hem.
  const bias=rr(-2,2), amount=detail===2?6:5, L=detail===2?6:detail===1?(r>.185?4:3):2, W=detail===2?12:detail===1?(r>.185?8:6):4;
  const cup=rr(.26,.64),pigment=C(silk[tone]),blue=tone===2||tone===5,green=tone===1||tone===6;
  const heart=C(blue?0x375d94:green?0x6a9848:0xbfc891),rim=C(blue?0xcadfff:green?0xedffd4:0xfffffe);
  for(let i=0;i<amount;i++){
   const yaw=bias+TAU*i/amount+rr(-.12,.12),inner=i%2,layer=(inner?.83:1)*rr(.94,1.08);
   const rip=rr(.8,1.3),slant=rr(-.10,.10),reach=rr(.91,1.11),phase=rr(0,6.28),rows=[];
   const pColor=mul(pigment,rr(.95,1.14));
   for(let j=0;j<=L;j++){
    const u=j/L,u2=u*u, row=[];
    for(let b=0;b<=W;b++){
     const a=b*2/W-1,roll=sin(a*8.6+u*1.3+phase)+.37*sin(a*16.1+phase-u);
     const phi=yaw+slant*u+a*(.57+.32*sin(u*2.56)+.049*sin(u*7.3+phase));
     const R=layer*reach*(.088+u*(1-.167*a*a+.027*sin(6.7*a+phase))+.048*roll*u2);
     const q=(cup+.141*inner)*u2+.152*u+.089*inner*u+.072*roll*rip*u2+slant*a*u+.08*a*a*u-.088*u2*u2;
     let front=lerp(heart,pColor,sm(0,.67,u));
     front=lerp(front,rim,u2*u2*(blue?.26:.42));
     let color=mul(front,(.99+.07*roll+.022*sin(20*a+phase))*(1-.075*a*a));
     if(blue&&j===0)color=C(ink);
     row.push([point(R*cos(phi),R*sin(phi),q),null,color])
    }
    rows.push(row)
   }
   for(let j=0;j<=L;j++)for(let b=0;b<=W;b++){
    let dir=sub(rows[min(L,j+1)][b][0],rows[max(0,j-1)][b][0]),side=sub(rows[j][min(W,b+1)][0],rows[j][max(0,b-1)][0]);
    rows[j][b][1]=unit(cross(dir,side))
   }
   function face(p,q,t){
    tri(p[0],q[0],t[0],p[2],48,p[1]);
    for(let a=0;a<3;a++){
      buf[len-17+a]=q[1][a];buf[len-14+a]=q[2][a];
      buf[len-7+a]=t[1][a];buf[len-4+a]=t[2][a]
    }
   }
   for(let j=1;j<=L;j++)for(let b=1;b<=W;b++){
    const a=rows[j-1][b-1],p=rows[j][b-1],q=rows[j][b],t=rows[j-1][b];
    face(a,p,q);face(q,t,a)
   }
  }
  // Velvet centre, pollen and a tiny fluted seed capsule.
  const top=point(0,0,.235),bottom=point(0,0,-.093),count=detail===2?16:detail?9:6;
  function radial(a,r,h){return point(r*cos(a),r*sin(a),h)}
  for(let j=0;j<count;j++){
   let t=bias+TAU*j/count,t1=t+TAU/count,m=radial(t,.163,.093),o=radial(t1,.163,.093);
   tri(m,o,bottom,0x38503f,48);tri(m,top,o,ink,48);
   if(detail){
    let h=.22+.069*sin(t*7),cap=radial(t,.244,h),side=radial(t+.16,.246,h+.016);
    tri(m,cap,radial(t+.25,.165,.088),ink,48);
    tri(cap,side,radial(t+.11,.233,h+.063),j%3?0x455b48:0xeada99,48)
   }
   if(detail===2){
    let a=radial(t,.089,.235),b=radial(t1,.089,.235);
    quad(a,b,radial(t1,.071,.135),radial(t,.071,.135),0x6e7243,48);
    tri(a,b,point(0,0,.26),j%2?0xa9a266:0x73684c,48)
   }
  }
 }
 // A loosely bunched stem takes a separate bent path, with narrow folded leaves.
 function stem(p,q,r,az,el,tone,level=1){
  const d=sub(q,p),size=hypot(...d),bend=rr(-.095,.095)*size;
  const control=lerp(p,q,.43); control[0]+=bend;control[1]+=.061*size;control[2]-=bend*.51;
  const at=t=>lerp(lerp(p,control,t),lerp(control,q,t),t),n=level===2?6:level?4:2;
  const thick=max(.005,min(.025,.051*r)),green=pick(foliage);
  for(let j=0;j<n;j++)line(at(j/n),at((j+1)/n),thick*(1-j*.4/n),green,level===2?5:3,48,thick*(1-(j+1)*.4/n));
  for(let j=0;j<level+2;j++){
   let a=az+j*2.39+rr(-.41,.4),s=.16+j*.156,base=at(s),bow=min(.39,size*.31)*rr(.71,1.19);
   let tip=plus(base,[bow*sin(a),bow*rr(.35,1.3),bow*cos(a)]),edge=[cos(a)*bow*.167,0,-sin(a)*bow*.167];
   let mid=lerp(base,tip,.45);mid[1]+=.19*bow;
   let A=pt(...base),B=pt(...tip),C=pt(...plus(mid,edge)),D=pt(...sub(mid,edge));mid[1]+=.069*bow;
   let M=pt(...mid);
   tri(A,M,C,green,48);tri(A,M,D,green,48);tri(B,M,C,green,48);tri(B,M,D,green,48)
  }
  head(...q,r,az,el,tone,level);
 }
 // Trailing cords of amaranth droop under the main flowers.
 function tassel(p,dir,size,drop){
  const u=sin(dir)*size,v=cos(dir)*size,phase=rr(0,6.28);
  function node(t){
   let a=1-(1-t)**3;
   return [p[0]+u*a+.022*sin(t*7+phase)*t,p[1]+size*.49*sin(t*PI)-drop*t*t,p[2]+v*a+.021*cos(t*6+phase)*t]
  }
  for(let j=0;j<10;j++){
   let r=max(.008,size*.1)*(1-.066*j);
   line(node(j/10),node((j+1)/10),r*rr(.65,1.16),j<2?0x48583a:pick([0x809952,0x97b16a,0xadca7b]),4,48,r)
  }
 }
 function bunchAt(x,y,z,s,az,reverse=1,detail=1){
  frame(x,y,z,az,()=>{
   s*=.88;
   const p=[0,.18*s,0],R=reverse,whiteTop=sin(x*4.04-z*1.28)>.62;
   cyl(0,.001,0,.207*s,.056*s,0x66685c,10,55,.21*s);
   cyl(0,.052*s,0,.205*s,.169*s,0x9eae9d,14,57,.123*s);
   cyl(0,.218*s,0,.127*s,.018*s,0xdfd5ad,14,55);
   // Asymmetry in height and handedness is intentional.
   for(let [X,Y,Z,r,a,e,col,l] of [
     [.19,2.38,-.07,.406,.23,.09,0,detail===2?2:1],
     [-.512,1.91,.042,.334,-.57,.344,3,detail===2?2:1],
     [.628,1.497,.13,.286,.58,.21,1,1],
     [-.159,1.178,.32,.196,-.06,.31,2,1],
     [.257,.715,.221,.214,.12,.537,4,0],
     [-.419,.925,-.15,.167,-.84,.61,6,0]
   ]){
    const q=[X*s*R*rr(.78,1.26),Y*s*rr(.90,1.075),Z*s];
    stem(p,q,r*s*rr(.78,1.02),a*R+rr(-.215,.214),e+rr(-.143,.137),whiteTop?(col===0?3:col===3?0:col):col,l);
   }
   // Olive branchlets between the stems keep the lower third green and translucent.
   for(let a of [-1.87,-.52,.98,2.78]){
    let tip=[s*.49*sin(a),s*rr(.52,1.31),s*.39*cos(a)];
    line(p,tip,.005*s,0x4b6945,3,48);
    for(let j=0;j<6;j++){
     let t=.25+.122*j,base=lerp(p,tip,t),dir=a+(j%2?1:-1)*1.16;
     let end=plus(base,mul([.152*sin(dir),.136,.152*cos(dir)],s)),mid=lerp(base,end,.54);
     let edge=mul([cos(dir),0,-sin(dir)],s*.032);
     quad(pt(...base),pt(...plus(mid,edge)),pt(...end),pt(...sub(mid,edge)),pick(foliage),48)
    }
   }
   for(let i=0;i<2;i++){
    let b=[(.12-.27*i)*s*R,(.692+.084*i)*s,.079*s],a=(.6-.81*i)*R;
    line(p,b,.009*s,0x575637,4,48);
    tassel(b,a,(.36+.08*i)*s,(.53+.11*i)*s)
   }
  })
 }
 function accent(x,y,z,s,az,tone){
  s*=.81;let p=[x,y,z];stem(p,[x+.115*s*sin(az),y+s*.396,z+s*.097*cos(az)],.133*s,az,.525,tone,1);
  if(sin(x*7.76+z*2.731+y*4)>.12)stem(p,[x-.134*s*cos(az),y+.23*s,z+.147*s*sin(az)],.095*s,az-.43,.72,tone===3?0:3,0);
 }
 try{
  seed=71110;
  frame(3,H,0,hotelA,()=>{
   // Deep bronze entrance and the two gravel beds of the approach.
   bunchAt(9.47,0,2.18,1.16,1.56,1,1);
   bunchAt(9.84,0,-2.14,.91,1.25,-1,1);
   for(let s of [-1,1]){
    for(let i=0;i<4;i++)accent(2.94+i*1.23,.038,1.36*s,.89+.35*cos(i*4+s),-s>0?0:PI,i===1?3:1)
   }
   // Cut foliage along the facade, leaving the view across the water open.
   seed=39211;
   for(let [z,r,o] of [[-12.14,.91,1],[-6.57,.778,-1],[2.67,.88,-1],[6.02,.985,-1],[15.12,.96,-1]])
    bunchAt(-3.69,0,z,r,-PI*.49+.22*sin(z),o,1);
   // Upper pool console, the lounge and drinks tables.
   if(k===5||k===6){
    for(let s of [-1,1]){
     bunchAt(-6.42+2.25*s,0,-13.232,s<0?1.18:.89,-s*.283,s,2);
     for(let j=0;j<2;j++)accent(-6.42+s*(.73+.32*j),.045,-12.734,1.52+j*.31,.136*s,j===0?3:5)
    }
   }
   if(k===6){
    for(let t of [-11.2,-2.16])for(let x of [-8.35,-4.27]){
      let az=x===-8.35?1.16:-1.18;
      accent(x,0,t,1.26,az,1);accent(x,3.256,t,1.12,az,0);
      tassel([x,3.53,t],az,.507,.837)
    }
   }
   seed=48110;
   if(k===5){
    for(let center of [-5.89,5.89]){
     for(let j=0;j<9;j++)accent(longX,.833,center+(j-4)*.946,j%3===0?.8:.613,j%2?-1.21:.85,j===2||j===7?2:j%2?0:1);
     for(let x of [-8.04,-5.06])for(let s of [-1,1]){
      let z=center+s*4.26,a=x===-8.04?.84:-.806;
      // At the four ends and the high corners. Cross the terrace by the unadorned centre.
      accent(x,.266,z,1.15,a,0);
      let h=3.649;
      for(let j=0;j<3;j++){
       let t=j*2.4+z*.58,v=[x+.182*cos(t),h+.146*sin(t),z+.232*sin(t)];
       stem([x,h-.168,z],v,j===0?.174:.131,t,-.518,j===2?6:0,j===0?1:0);
      }
      tassel([x,h,z],s<0?PI-.134:.111,.349,.66)
     }
    }
   }
   if(k===1)for(let [x,z] of pods)accent(x,1.225,z,.666,z,x< -7?0:1);
   if(k===6||k===7)for(let [x,z] of cocktails.slice(0,k===6?3:7))accent(x,1.152,z,.671,z,0);
   if(k===4){
    bunchAt(-2.658,0,-15.133,1.09,.29,1,2);bunchAt(1.862,0,-14.873,.918,-.44,-1,2);
    for(let i=0;i<4;i++)accent(2.954,1.203,-6.334-2.28*i,.902,PI*-.384,i%2?3:0)
   }
   if(k>=0){
    for(let i=0;i<3;i++){
     let x=-1.76+2.92*i;
     for(let j=-2;j<=2;j+=2)accent(x,1.039,9.93+j*.784,.65,.64*sin(j+i)+PI,j===0?3:5)
    }
    if(k===3){
     bunchAt(-2.53,0,15.982,.959,2.772,-1,2);bunchAt(3.41,0,15.714,1.055,-2.831,1,2)
    }
   }
  });
  // The rippling chapel veil stays visible between two uneven, outward-facing installations.
  seed=1993;
  frame(...chap,ca,()=>{
   bunchAt(-2.369,0,1.762,1.172,.274,1,2);
   bunchAt(2.186,0,1.701,.936,-.385,-1,2);
   for(let s of [-1,1]){
    for(let j=0;j<4;j++)accent(s*(1.4+j*.61),.071,1.815+.104*cos(j*2.3),1.212+.381*sin(j*1.61),.38*s,j===2?5:j%2?0:1);
    if(k>=0){
     for(let j=0;j<3;j++)accent(1.05*s,.061,3.37+j*2.38,.899+.142*cos(j*3),-.3*s,j%2?5:0);
     for(let i=0;i<3;i++)accent((.142+.22*i)*s,1.056,.965,.437,.513*s,i===0?3:0)
    }
   }
   bunchAt(4.478,0,7.94,.681,-1.45,-1,1);
   bunchAt(-4.312,0,7.71,.812,1.899,1,1)
  });
  seed=16735;
  frame(...bio,.29,()=>{
   bunchAt(7.265,0,-5.24,.97,-PI*.409,-1,1);
   bunchAt(-9.581,0,-2.47,.821,PI*.48,1,1);
   bunchAt(9.711,0,1.515,1.044,-PI*.655,1,1);
   if(k===7){
    for(let s of [-1,1]){
     bunchAt(5.016,0,-3.85+s*1.861,s===1?.913:.784,-PI*.5-.154*s,s,2);
     for(let j=0;j<2;j++)accent(4.644,0,-3.85+s*(.676+j*.306),1.42+.325*j,-PI*.5+.246*s,j?3:1)
    }
   }
  })
 }finally{seed=oldSeed}
}

let seaClock=0,follow='',followDist=1,crane=0,azimuth=0,lastPose=null;
// Use separate vertex buffers for the artwork and the vessel. Never change the site mesh.
function independent(draw){
 const backup=[buf,len,origin,angle,seed];
 try{buf=new Float32Array(2**21);len=0;origin=[0,0,0];angle=0;draw();return buf.slice(0,len)}
 finally{[buf,len,origin,angle,seed]=backup}
}
function cruise(t){
 let x=t*.019+.06,heading=atan2(-59*sin(x),117*cos(x));
 return {cen:[-244+59*cos(x),.012*sin(1.09*t),27+117*sin(x)],yaw:heading}
}
function followPose(){
 const ratio=innerWidth/innerHeight;
 if(follow==='host'){
  let a=newlyweds(2,partyTime),q=ca+azimuth+.069+.085*sin(partyTime*.44);
  let length=2.86*followDist,alpha=cl(.074+crane,-.33,1.08);
  const focus=1-sm(.44,1,followDist);const target=plus(a.middle,rot(.073*focus,.946+.495*focus+.072*sm(1.05,.48,ratio),.042,ca));
  return pose(plus(target,rot(0,length*sin(alpha),length*cos(alpha),q)),target)
 }
 let {cen,yaw}=cruise(seaClock),q=yaw+azimuth+1.153+.137*sin(seaClock*.11),angle=cl(.19+crane,.039,1.49);
 let length=41.4*followDist,tar=plus(cen,rot(0,4.6,2.,yaw));
 return pose(plus(tar,rot(0,sin(angle)*length,cos(angle)*length,q)),tar)
}
function rememberView(){
 if(!follow)lastPose={p:{...p,eye:p.eye.slice()},stopID,mode,wedding,stage,lightMode,partyTime,running,attendees};
}
function returnToView(){
 if(!lastPose){place(16);return}
 let back=lastPose;lastPose=null;follow='';
 ({p,stopID,mode,wedding,stage,lightMode,partyTime,running,attendees}=back);
 keys={};joy=[0,0];blend=null;requestShadow=true;$('fade').classList.remove('go');showInfo()
}
function lockCamera(which){
 if(!glRender){hint('Open the HTML in Chrome or Safari with WebGL 2 for this view.');return}
 closePanel();if(follow===which){returnToView();return}
 rememberView();tour=false;follow=which;
 pressed.clear();keys={};joy=[0,0];crane=0;azimuth=0;followDist=1;
 if(which==='host'){
  cameoTime=partyTime=0;stage=2;stopID=5;wedding=true;attendees=45;lightMode=1
 }else{stopID=13;lightMode=0}
 running=true;mode='fly';blend=null;$('fade').classList.remove('go');p=followPose();requestShadow=true;showInfo()
}
function lensFollow(){
 if(follow==='boat')return 2.24*min(1,innerWidth/innerHeight*.65);
 return 2.12*min(1,innerWidth/innerHeight*1.42)
}

function planDraw(k){
 if(k>=5)return poolPlan(k);
 let ch=k===2,bar=k===4,dr=k===1,supperRoom=k===3,prep=k===0;
 let [u,v,w,d]=ch?[-5.65,-2.62,11.3,14.4]:dr?[-15.72,-6.69,13.3,21.5]:bar?[-3.9,-18.05,10.3,16.9]:supperRoom?[-3.9,1.56,10.3,16.9]:[-126,-55,160,139];
 let earth='#d9c7aa',ink='#29423e',white='#fffcf4',honey='#c19468',fill=bar?'#cfaf8a':'#d7bd99',c='#9f4b39';
 let svg='<svg xmlns="http://www.w3.org/2000/svg" aria-label="'+roles[k]+' conceptual floor plan" viewBox="'+[u,v,w,d].join(' ')+'" role="img">';
 const rect=(x,z,X,Z,clr,r=0)=>{svg+='<rect x="'+(x-X/2)+'" y="'+(z-Z/2)+'" width="'+X+'" height="'+Z+'" rx="'+r+'" fill="'+clr+'"/>'},
 dot=(x,z,R,clr)=>{svg+='<circle cx="'+x+'" cy="'+z+'" r="'+R+'" fill="'+clr+'"/>'},
 label=(x,z,s,size=.38,clr=ink)=>{svg+='<text x="'+x+'" y="'+z+'" text-anchor="middle" fill="'+clr+'" font-family="system-ui,sans-serif" font-weight="550" font-size="'+size+'">'+s+'</text>'};
 let people=poseList(k,partyTime,wedding?attendees:0);
 if(prep){
 rect(-46,14,160,139,'#c7c2a4');
 let sea='-126,-55 ';for(let j=-55;j<85;j++)sea+=shoreline(j)+','+j+' ';svg+='<polygon points="'+sea+'-126,84" fill="#6b9496"/>';
 for(let [a,b,r] of paths)svg+='<path d="M'+a[0]+' '+a[2]+'L'+b[0]+' '+b[2]+'" stroke="'+white+'" stroke-width="'+(2*r)+'"/>';
 for(let [x,y,z,a,W,D] of pads){svg+='<g transform="translate('+x+' '+z+') rotate('+(-a*180/PI)+')">';rect(0,0,W*2,D*2,'#907059');svg+='</g>'}
 label(-2,-24,'Gate &amp; pool',4.4);label(-49,15,'Chapel',4.4);label(-96,69,'Shore',4.3);label(-59,-11,'Switchback',4.1);
 }else if(ch){
 rect(0,4.3,10.1,12.7,earth);rect(0,-.8,4.2,2.1,ink);label(0,-.61,'Chapel',.44,white);
 rect(0,5.92,1.46,9.3,'#a6b4a1');rect(0,.84,1.43,.68,white);
 for(let a of poseList(2,0,45)){let [x,z]=local(a.pos[0],a.pos[2],[...chap,ca]);rect(x,z,.44,.42,white,.05)}
 }else if(dr){
 rect(-8.68,4.1,10.67,21.62,earth);
 let pts='-15.72,-6.69 ';for(let j=-6.69;j<15;j+=.15){let t=(j+17.8)/35.6;pts+=(-13.6+1.6*cos(6.55*t-.35)+1.2*t+3.78*pow(sin(PI*t),.44))+','+j+' '}
 svg+='<polygon points="'+pts+'-15.72,15" fill="#568b91"/>';label(-12.9,6.1,'Pool',.56,white);
 for(let [x,z] of pods)dot(x,z,.395,white);
 for(let z of [-5,4,8,13])dot(-3.69,z,.39,'#737950');
 label(-6.48,13.73,'To dinner',.48);
 }else{
 let z=bar?-9.85:9.85;
 rect(1.09,z,8.7,15.46,earth);rect(5.85,z,.83,15.73,ink);for(let a of [-1,1])rect(1.5,z+a*7.7,9.4,.46,ink);
 for(let i=0;i<9;i++)rect(-3.16,z-7.5+i*1.875,.13,.13,ink);
 if(bar){rect(-.23,-9.6,4.52,7.44,honey);rect(3.21,-9.85,1.34,8.55,ink);
 svg+='<g transform="rotate(-90 3.21 -9.85)">';label(3.21,-9.72,'Bar',.44,white);svg+='</g>';
 rect(-.42,-15.58,2.3,.82,ink);label(-.42,-15.46,'DJ',.37,white);label(-.16,-3.18,'To terrace',.36)
 }else{
 for(let i=0;i<3;i++){let x=-1.76+2.92*i;rect(x,z+.08,.92,5.84,white,.05);label(x,z+.15,String(i+1),.43)}
 for(let i=0;i<4;i++)rect(4.79,3.78+i*3.59,.48,1.46,honey);
 label(.63,4.26,'Dining room',.39);label(.6,15.48,'3 × 15 places',.4)
 for(let a of poseList(3,0,45)){let [x,z]=local(a.pos[0],a.pos[2],[3,H,0,hotelA]);rect(x,z,.44,.42,honey,.05)}
 }}
 for(let a of people){let [x,z]=prep?[a.pos[0],a.pos[2]]:local(a.pos[0],a.pos[2],ch?[...chap,ca]:[3,H,0,hotelA]);
 dot(x,z,prep?1.38:.218,ink);dot(x,z,prep?.98:.136,prep?'#ffb785':c)}
 let a=prep?10:1,xx=u+w-.95*a,zz=v+d-.46*a;
 rect(xx,zz,a,.06*a,ink);label(xx,zz-.19*a,a+' m',.33*a);
 $('diagram').innerHTML=svg+'</svg>';
 $('cap').textContent='Illustrative plan · '+people.length+' guests';
 $('planName').textContent=roles[k];
 $('planText').textContent=['Guests are spread across the entrance, pool terrace, switchback and chapel. This is a snapshot of the setup animation.','Nine proposed cocktail tables along the upper pool. The walkway narrows along the curve.','Forty-five seats facing St. Anthony’s. Four seats on one side and five on the other leave a central aisle.','Three long tables with 14 places along the sides and one at the end of each.','Furniture is cleared from the bar lounge. The DJ is at the far end, leaving the bar accessible on the right.'][k];
 $('metric').textContent=['The route bends repeatedly downhill. The slope and buggy access need checking.','Each tabletop is about 0.8 m across. In the 45-person model the closest guest stands about 1.6 m from the pool, measured to their centre. Confirm a clear service route.','Model spacing is 1.19 m between rows and 1.88 m between the inner chair edges. Check the actual courtyard width.','The model leaves about 0.95 m between opposing chair backs. This may feel tight when guests stand up during service.','The proposed floor is 4.5 × 7.4 m. '+people.filter(p=>p.task==='dance').length+' on the floor, '+people.filter(p=>p.task!=='dance').length+' alongside. Confirm the available width after furniture removal.'][k];
 if(prep)$('metric').textContent+=' The scale bar here is 10 m.';if(!wedding)$('cap').textContent='Wedding furniture preview · 0 guests';
 planSelector(k)
}
function planSelector(k){
 $('planNav').innerHTML='';roles.forEach((v,i)=>{let b=document.createElement('button');b.textContent=v;b.setAttribute('aria-pressed',String(i===k));b.onclick=()=>planDraw(i);$('planNav').append(b)});
 $('goThere').onclick=()=>switchStage(k)
}
function poolPlan(k){
 const people=poseList(k,partyTime,wedding?attendees:0),cove=k===7,dinner=k===5;
 let n=people.length,here=cove?min(n,12):n,ink='#233d38',paper='#fffdf2',deck='#ddc9a9',honey='#ba8c55',sea='#537f85',pale='#e8f1e8';
 let svg='<svg xmlns="http://www.w3.org/2000/svg" aria-label="'+roles[k]+' conceptual floor plan" viewBox="'+(cove?'-12.1 -7.3 24.2 14.35':'-16.5 -1 31 16.35')+'" role="img">';
 let rect=(x,y,w,h,fill,r=0)=>{svg+='<rect x="'+(x-w/2)+'" y="'+(y-h/2)+'" width="'+w+'" height="'+h+'" rx="'+r+'" fill="'+fill+'"/>'};
 let text=(x,y,v,s=.48,c=ink)=>{svg+='<text x="'+x+'" y="'+y+'" text-anchor="middle" fill="'+c+'" font-family="system-ui,sans-serif" font-weight="570" font-size="'+s+'">'+v+'</text>'};
 let dot=(x,y,r,c)=>{svg+='<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+c+'"/>'};
 let poly=(pts,c)=>{svg+='<polygon points="'+pts.map(p=>p.join(',')).join(' ')+'" fill="'+c+'"/>'};
 let path=(pts,c,width=.05)=>{svg+='<polyline points="'+pts.map(p=>p.join(',')).join(' ')+'" fill="none" stroke="'+c+'" stroke-width="'+width+'"/>'};
 let translate=p=>{let [x,z]=local(p[0],p[2],cove?[...bio,.29]:[3,H,0,hotelA]);return cove?[x,z]:[z,-x]};
 if(cove){
 rect(0,0,23,12,deck,.12);let p=[];
 for(let j=0;j<=128;j++){let a=j*TAU/128;p.push([cos(a)*9.5,.5+sin(2*a)*1.12-2.85*sin(a)])}poly(p,sea);text(0,.66,'Seafront pool',.56,pale);
 rect(5.1,-3.85,.85,2.25,ink,.12);
 text(5.1,-3.71,'DJ',.37,paper);text(7.31,-3.75,'Booth',.445);
 for(let z of [-5.43,-2.27])rect(5.1,z,.46,.54,ink,.05);
 for(let x of [-8.52,-1.47,6.3])dot(x,-5.7,.084,honey);
 text(-3.1,-6.45,'Loungers removed',.45);text(0,5.25,'← Toward the shore',.48);
 dot(-10.23,-4.88,.75,'#87916d');dot(9.1,-2.89,1.08,'#87916d');
 rect(9.8,5.47,2,.084,ink);text(9.8,5.18,'2 m',.41)
 }else{
 rect(-1,7.23,31,14.55,deck);
 for(let s of [-1,1]){rect(s*9.38,1.54,14.76,3.3,ink,.06);for(let z=2.35;z<16;z+=1.875)rect(s*z,3.2,.12,.19,honey)}
 text(-8.88,1.81,'Bar lounge',.56,paper);text(8.38,1.81,'Fílema',.56,paper);
 rect(0,4.35,3.2,9.24,'#eddec4');
 text(0,.73,'Entry',.48);text(0,1.6,'↓',.86);
 let p=[],q=[];for(let j=0;j<=170;j++){let z=-16.5+31*j/170,t=(z+17.8)/35.6,R=13.6-1.6*cos(6.55*t-.35)-1.2*t,u=sin(PI*t)**.44;p.push([z,R-3.78*u]);q.push([z,R+.6*u])}
 poly([...p,...q.reverse()],sea);text(0,13.43,'Upper pool',.61,pale);
 rect(-13.25,6.42,.84,2.28,ink,.11);text(-13.25,6.59,'DJ',.39,paper);
 for(let s of [-1,1])rect(-13.25,6.42+s*1.58,.41,.53,ink,.035);
 text(-13.25,4.06,'Booth',.46);text(-11.8,6.65,'→',.86);
 if(dinner){
 for(let side of [-1,1]){
 let z=side*5.89;rect(z,6.55,8.58,1.18,paper,.08);
 rect(z,6.55,8.58,.44,'#e1b494');
 for(let s of [-1,1])for(let u of [-1,1])dot(z+s*4.26,6.55+1.49*u,.208,honey);
 text(z,4.39,side<0?'22 seats':'23 seats',.5);
 for(let i=0;i<11;i++){let x=z+(i-5)*.78;dot(x,6.55,.09,honey)}
 }
 for(let i=0;i<45;i++){let [x,z]=banquetSeat(i);rect(z,-x,.48,.48,'#a78057',.067)}
 text(0,6.31,'3.2 m',.535);
 path([[-1.59,6.5],[-1.59,6.84],[-1.59,6.67],[1.59,6.67],[1.59,6.5],[1.59,6.84]],ink);
 text(0,7.63,'gap',.45);text(-6.1,8.91,'Canopy bases in gold',.42);
 }else{
 rect(-6.44,6.31,8.4,4,'#c79668',.07);
 for(let x of [-11.2,-2.16])for(let y of [4.27,8.35])dot(x,y,.111,honey);
 for(let [x,z] of cocktails.slice(0,3))dot(z,-x,.383,paper);
 text(-6.5,3.88,'Dance floor',.475);text(6.45,3.98,'Cocktails',.485);text(0,6.69,'Crossing',.41);
 }
 rect(12.5,13.85,2,.082,ink);text(12.5,13.59,'2 m',.43);
 text(-14.65,14.96,'← North',.45)
 }
 for(let a of people.slice(0,here)){let [x,y]=translate(a.pos);dot(x,y,.216,ink);dot(x,y,.141,'#c85b3e')}
 $('diagram').innerHTML=svg+'</svg>';
 $('planName').textContent=roles[k];$('cap').textContent='Illustrative plan · '+n+' guests'+(cove?' · '+here+' here':'');
 $('planText').textContent=dinner?'Two 8.58 × 1.18 m tables with 78 cm per place. Eleven sit along each side. One extra seat at the south end brings the total to 45. The DJ faces down the terrace.':cove?'The booth faces along the deck. '+here+' guests are shown by the lower pool and '+(n-here)+' stay upstairs. Try short sets before dinner, in small groups.':'After dinner, clear both tables and canopies. Keep the DJ at the north end and set out three cocktail tables beyond the entry. '+people.filter(p=>p.task==='dance').length+' dance and '+people.filter(p=>p.task==='sip').length+' are at drinks.';
 $('metric').textContent=dinner?'The 3.2 m gap is between tabletops. A canopy base comes within about 1.2 m of the water. Confirm base sizes, wind limits and service space.':cove?'The walkway narrows along the pool. Check access, cable routing and water separation. Keep the 45-person party upstairs.':'A 4 × 8.4 m floor leaves about 1.1 m to the pool at its narrowest. This assumes the pots and loungers move. Ask the venue to verify clearances before booking.';
 planSelector(k)
}


const $=s=>document.getElementById(s),canvas=$('view');
let free=true,highDetail=true;
// Both stereo compositions are stored as 4-bit differential samples. Decode locally to standard PCM.
function recording(data){
 let a=atob(data),n=a.length;
 let raw=new ArrayBuffer(44+n*4),dv=new DataView(raw),w=new Int16Array(raw,44);
 let put=(i,s)=>{for(let j=0;j<s.length;j++)dv.setUint8(i+j,s.charCodeAt(j))};
 put(0,'RIFF');dv.setUint32(4,36+n*4,true);put(8,'WAVEfmt ');dv.setUint32(16,16,true);
 dv.setUint16(20,1,true);dv.setUint16(22,2,true);dv.setUint32(24,44100,true);dv.setUint32(28,176400,true);
 dv.setUint16(32,4,true);dv.setUint16(34,16,true);put(36,'data');dv.setUint32(40,n*4,true);
 const steps=[7,8,9,10,11,12,13,14,16,17,19,21,23,25,28,31,34,37,41,45,50,55,60,66,73,80,88,97,107,118,130,143,157,173,190,209,230,253,279,307,337,371,408,449,494,544,598,658,724,796,876,963,1060,1166,1282,1411,1552,1707,1878,2066,2272,2499,2749,3024,3327,3660,4026,4428,4871,5358,5894,6484,7132,7845,8630,9493,10442,11487,12635,13899,15289,16818,18500,20350,22385,24623,27086,29794,32767];
 for(let s=0;s<2;s++){
 let pred=0,ix=42;
 for(let i=0;i<n;i++){let b=(a.charCodeAt(i)>>(4*s))&15,q=b&7;
 pred=cl(pred+(b>7?-1:1)*((steps[ix]*(2*q+1))>>3),-32768,32767);
 w[i*2+s]=pred;ix=cl(ix+(q<4?-1:2*(q-3)),0,88)}
 }
 for(let s=0;s<2;s++){
 let jump=w[s]-w[(n-1)*2+s];for(let j=0;j<90;j++)w[2*j+s]-=Math.round(jump*.5*(1+cos(PI*j/90)))
 }
 return new Blob([raw],{type:'audio/wav'})
}
const sequence=[24,25,26,27,28,29,30,0,1,12,2,14,5,6,23,17,16,22,18,19,20,21,3,11,15,4,7,8,13,9,10];
const songs=[weddingData[0],weddingData[1]];
const songNames=['Маковий цвіт · 116 BPM','Blue Hour · DJ set · 126 BPM'],clips=[];
let playing=false,choice=null,selectedTrack=-1,soundTicket=0;
function musicForView(){
 return Number(wedding && !follow && !tour && [4,6,7].includes(stage))
}
function setMusic(){
  playing=!$('player').paused;
  const club=musicForView();
  $('music').setAttribute('aria-pressed',String(playing));
  $('music').setAttribute('aria-label',(playing?'Pause ':'Play ')+(club?'DJ music':'music'));
  $('music').title=songNames[club];
  $('musicText').textContent=playing?(club?'Pause DJ':'Pause'):(club?'DJ music':'Music');
}
function cueMusic(manual=false){
 const el=$('player'),next=musicForView(),changed=selectedTrack!==next;
 if(choice===null&&next===1)choice=true;
 if(!manual&&!changed){setMusic();return}
 let ticket=++soundTicket;
 if(!choice){
  if(!el.paused)el.pause();
  setMusic();return
 }
 try{
  if(changed){
   if(!clips[next])clips[next]=URL.createObjectURL(recording(songs[next]));
   el.src=clips[next];selectedTrack=next;
  }
  el.volume=Number($('volume').value)/100*(next?.86:1);
  const onFail=()=>{if(ticket===soundTicket){choice=false;setMusic();hint('Tap Music to play the soundtrack')}};
  el.play().then(()=>{if(ticket===soundTicket){setMusic();hint(songNames[next])}},onFail);
 }catch(e){choice=false;hint('Tap Music to play the soundtrack')}
 setMusic()
}
function toggleMusic(){
 choice=$('player').paused;
 cueMusic(true)
}

let p=pose(...track[0].slice(2,4)),stopID=0,mode='orbit',lightMode=0,wedding=true,requestShadow=true,dirty=true,opened='',pins=[],blend=null,tour=false,trail=0,lastTime=0,keys={},pressed=new Map(),moving=false,joy=[0,0],selectedPhoto=0,hintEnd=0;
const icon=(n)=>'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.55" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'+({left:'<path d="m15 5-7 7 7 7"/>',right:'<path d="m9 5 7 7-7 7"/>',close:'<path d="M5 5l14 14m0-14L5 19"/>',info:'<circle cx="12" cy="12" r="9"/><path d="M11 11h1v6h1m-2 0h1m0-10v.6"/>',sun:'<circle cx="12" cy="12" r="4"/><path d="M12 2v3m0 14v3M2 12h3m14 0h3M5 5l2 2m10 10 2 2M19 5l-2 2M7 17l-2 2"/>',gold:'<path d="M2 16h20M6 20h12M7 16a5 5 0 1 1 10 0M3 9l2 1m16-1-2 1M12 3v3M6 4l1 2m11-2-1 2"/>',dusk:'<path d="M15 3a9 9 0 1 0 6 13A9 9 0 0 1 15 3Z"/>',rings:'<circle cx="8.3" cy="13" r="6.3"/><circle cx="15.7" cy="13" r="6.3"/><path d="m14 4 2-2 2 2-2 2z"/>',expand:'<path d="M4 9V4h5m6 0h5v5M4 15v5h5m6 0h5v-5"/>',walk:'<circle cx="14" cy="4" r="2"/><path d="m6 12 3-4 4-1-2 7 4 3 1 5m-5-8-2 4-4 3m8-14 3 5h4"/>',map:'<path d="m3 5 6-2 6 2 6-2v16l-6 2-6-2-6 2zm6-2v16m6-14v16"/>',plane:'<path d="m3 11 18-8-7 18-3-7zM11 14 21 3"/>',play:'<path d="M6 4v16l14-8z" fill="currentColor"/>',pause:'<path d="M8 5v14m8-14v14" stroke-width="3"/>',list:'<path d="M4 6h2m4 0h10M4 12h2m4 0h10M4 18h2m4 0h10"/>',camera:'<rect x="2" y="6" width="20" height="15" rx="3"/><circle cx="12" cy="13" r="4"/><path d="m7 6 2-3h6l2 3"/>'}[n]||'')+'</svg>';
function initGL(){
 let gl=canvas.getContext('webgl2',{alpha:false,antialias:false,powerPreference:'high-performance'});
 if(!gl)throw Error('WebGL 2 unavailable');
 let helpers='#version 300 es\nprecision highp float;\nprecision highp int;\n';
 function shader(kind,src){let s=gl.createShader(kind);gl.shaderSource(s,helpers+src);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));return s}
 function program(v,f){let a=gl.createProgram();gl.attachShader(a,shader(gl.VERTEX_SHADER,v));gl.attachShader(a,shader(gl.FRAGMENT_SHADER,f));gl.linkProgram(a);if(!gl.getProgramParameter(a,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(a));let u={};for(let k of 'eye sun cam lightCam lens light time pass setting shadows grain groundMap album mapped party viewport nearOrigin nearMap leaves skyVolume waterY reflectedMap zTex colTex quality volumeReady vessel bow afloat'.split(' '))u[k]=gl.getUniformLocation(a,k);return {a,u}}
 let depthProgram=program(meshV,depthF),
mesh=program(meshV,meshF),skyProgram=program(skyV,skyF),sp=program(splatV.replace('layout(location=0) in vec3 mu;', 'layout(location=4) in vec2 vertexCorner;\nlayout(location=0) in vec3 mu;').replace(/vec2 t=vec2\(\(gl_VertexID[^;]+;/,'vec2 t=vertexCorner;'),splatF);
 function vao(data,instance){
 let a=gl.createVertexArray();gl.bindVertexArray(a);let b=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,b);gl.bufferData(gl.ARRAY_BUFFER,data,instance?gl.DYNAMIC_DRAW:gl.STATIC_DRAW);
 for(let i=0;i<4;i++){gl.enableVertexAttribArray(i);gl.vertexAttribPointer(i,i===3?1:3,gl.FLOAT,false,40,i*12);gl.vertexAttribDivisor(i,instance?1:0)}return {a,b}}
 let M=vao(buf,false),D=vao(new Float32Array(10),false),V=vao(new Float32Array(10),false),S=vao(gs,true);
 const hull=independent(yachtHull),vesselBuffer=vao(hull,false),vesselCount=hull.length/10,bloomBuffer=vao(new Float32Array(10),false);
 let gardenStage=-99,gardenCount=0;
 function refreshGarden(k){
  if(gardenStage===k)return;
  gardenStage=k;let stems=independent(()=>flowerVenue(k));gardenCount=stems.length/10;
  gl.bindBuffer(gl.ARRAY_BUFFER,bloomBuffer.b);gl.bufferData(gl.ARRAY_BUFFER,stems,gl.STATIC_DRAW)
 }
 gl.bindVertexArray(S.a);

 let corner=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,corner);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([-1,-1,1,-1,-1,1,1,1]),gl.STATIC_DRAW);gl.enableVertexAttribArray(4);gl.vertexAttribPointer(4,2,gl.FLOAT,false,0,0);
 const maxSide=gl.getParameter(gl.MAX_TEXTURE_SIZE),big=maxSide>=4096&&innerWidth>850;
 let size=big?3584:min(2048,maxSide),nearSize=big?2560:min(1536,maxSide);
 gl.pixelStorei(gl.UNPACK_ALIGNMENT,1);
 function bind(i,t){gl.activeTexture(gl.TEXTURE0+i);gl.bindTexture(gl.TEXTURE_2D,t)}
 function alloc(i,t,w,h,format,data=null){
  bind(i,t);
  let z=format===gl.DEPTH_COMPONENT24,red=format===gl.R8;
  gl.texImage2D(gl.TEXTURE_2D,0,format,w,h,0,z?gl.DEPTH_COMPONENT:red?gl.RED:gl.RGBA,z?gl.UNSIGNED_INT:gl.UNSIGNED_BYTE,data)
 }
 function texture(i,n,d,repeat,depth=false,rgba=false){
  let t=gl.createTexture();alloc(i,t,n,n,depth?gl.DEPTH_COMPONENT24:rgba?gl.RGBA8:gl.R8,d);
  for(let k of [gl.TEXTURE_WRAP_S,gl.TEXTURE_WRAP_T])gl.texParameteri(gl.TEXTURE_2D,k,repeat?gl.REPEAT:gl.CLAMP_TO_EDGE);
  gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,depth?gl.NEAREST:repeat?gl.LINEAR_MIPMAP_LINEAR:gl.LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,depth?gl.NEAREST:gl.LINEAR);if(repeat)gl.generateMipmap(gl.TEXTURE_2D);return t
 }
 function mip(i,t){bind(i,t);gl.generateMipmap(gl.TEXTURE_2D);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR)}
 function attach(z,c){
  let fb=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,fb);
  gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,z,0);
  if(c)gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0,gl.TEXTURE_2D,c,0);
  else {gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE)}
  gl.bindFramebuffer(gl.FRAMEBUFFER,null);return fb
 }
 texture(1,256,noise,true);texture(2,G,heights,false);
 let depth=texture(0,size,null,false,true),closeDepth=texture(4,nearSize,null,false,true);
 const leafData=Uint8Array.from(atob(weddingData[2]),c=>c.charCodeAt(0));
 const leafTexture=texture(5,512,leafData,true);
 let volumeReady=0,volume=gl.createTexture();
 gl.activeTexture(gl.TEXTURE0+6);gl.bindTexture(gl.TEXTURE_3D,volume);
 function uploadVolume(a,x,y,z){
  gl.texImage3D(gl.TEXTURE_3D,0,gl.R8,x,y,z,0,gl.RED,gl.UNSIGNED_BYTE,a);
  for(let p of [gl.TEXTURE_WRAP_S,gl.TEXTURE_WRAP_T,gl.TEXTURE_WRAP_R])gl.texParameteri(gl.TEXTURE_3D,p,gl.CLAMP_TO_EDGE);
  for(let p of [gl.TEXTURE_MIN_FILTER,gl.TEXTURE_MAG_FILTER])gl.texParameteri(gl.TEXTURE_3D,p,gl.LINEAR);
 }
 if(gl.getParameter(gl.MAX_3D_TEXTURE_SIZE)>=320){
  let data=atob(weddingData[3]),a=new Uint8Array(320*128*288),j=0;
  for(let i=0;i<data.length;i++){let b=data.charCodeAt(i);if(b===0||b===255){let count=data.charCodeAt(++i);a.fill(b,j,j+count);j+=count}else a[j++]=b}
  if(j===a.length){uploadVolume(a,320,128,288);volumeReady=1}
 }
 if(!volumeReady)uploadVolume(new Uint8Array([255]),1,1,1);
 let frame=attach(depth),localFrame=attach(closeDepth);
 const refl=texture(7,1,null,false,false,true),reflDepth=texture(8,1,null,false,true),sceneColor=texture(9,1,null,false,false,true),sceneZ=texture(10,1,null,false,true);
 const mirror=attach(reflDepth,refl),scene=attach(sceneZ,sceneColor);
 const aniso=gl.getExtension('EXT_texture_filter_anisotropic');
 gl.clearColor(0,0,0,0);
 let width0=0,height0=0,rw=0,rh=0,oldAnchor='',mirrorToken='',nearWait=0,mirrorTime=-20,nearOrigin=[0,0,0];
 const post=program(postV,postF);
 let prevEye=[900,500,700],prevFacing=[0,0,0],travel=0,coasting=false;
 function resize(w,h){
  width0=canvas.width=w;height0=canvas.height=h;
  rw=Math.round(min(1056,w*.618));rh=Math.round(min(1024,rw*h/w));
  alloc(7,refl,rw,rh,gl.RGBA8);alloc(8,reflDepth,rw,rh,gl.DEPTH_COMPONENT24);
  alloc(9,sceneColor,w,h,gl.RGBA8);alloc(10,sceneZ,w,h,gl.DEPTH_COMPONENT24);
  if(!gl.isContextLost?.())for(let target of [scene,mirror,frame,localFrame]){
   gl.bindFramebuffer(gl.FRAMEBUFFER,target);
   if(gl.checkFramebufferStatus(gl.FRAMEBUFFER)!==gl.FRAMEBUFFER_COMPLETE)throw Error('Insufficient render target resources')
  }
  gl.bindFramebuffer(gl.FRAMEBUFFER,null);mirrorToken='';
 }
 // Build bounded chunks once so geometry outside the view need not be shaded.
 let buckets=[],chunk=30*416;
 for(let off=0;off<len;off+=chunk){
  let top=min(len,off+chunk),lo=[1e6,1e6,1e6],hi=[-1e6,-1e6,-1e6];
  for(let i=off;i<top;i+=10)for(let j=0;j<3;j++){lo[j]=min(lo[j],buf[i+j]);hi[j]=max(hi[j],buf[i+j])}
  buckets.push([...lerp(lo,hi,.5),.501*hypot(...sub(hi,lo)),hi[1]])
 }
 function drawVisible(ranges,eye,cam,lx,ly,cut){
  let fx=hypot(1,lx),fy=hypot(1,ly);
  for(let [x,y] of ranges){
   let start=-1;
   for(let p=x;p<y;){
    let idx=floor(p/chunk),end=min(y,(idx+1)*chunk);
    let [a,b,c,r,top]=buckets[idx];a-=eye[0];b-=eye[1];c-=eye[2];
    let d=a*cam[6]+b*cam[7]+c*cam[8];
    let visible=top>cut&&d>-r&&abs(a*cam[0]+b*cam[1]+c*cam[2])*lx<d+fx*r&&abs(a*cam[3]+b*cam[4]+c*cam[5])*ly<d+fy*r;
    if(visible&&start<0)start=p;
    if(start>=0&&(!visible||end===y)){gl.drawArrays(gl.TRIANGLES,start/10,((visible?end:p)-start)/10);start=-1}
    p=end
   }
  }
 }


 let staticStage=-1,staticSize=0;let prevF=[],prevOn=null,prevPeople='',peopleCount=0,shadowTime=-1;
 let atlasReady=false;
 gl.activeTexture(gl.TEXTURE0+3);let album=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,album);
 gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,1,1,0,gl.RGBA,gl.UNSIGNED_BYTE,new Uint8Array([180,160,130,255]));gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR);
 if(typeof Image!=='undefined'){
 let data=document.createElement('canvas');let sizeA=maxSide>=4096?4096:2048,tileSize=sizeA>>2;data.width=data.height=sizeA;let c=data.getContext('2d');
 c.fillStyle='#b2957b';c.fillRect(0,0,sizeA,sizeA);c.imageSmoothingQuality="high";
 Promise.all(samples.map(([id,x,y,w,h],j)=>new Promise(resolve=>{
 let im=new Image();im.onload=()=>{let X=im.naturalWidth,Y=im.naturalHeight;c.drawImage(im,x*X,y*Y,w*X,h*Y,j%4*tileSize,floor(j/4)*tileSize,tileSize,tileSize);resolve(true)};
 im.onerror=()=>resolve(false);im.src=photos[id]
 }))).then(done=>{
 gl.activeTexture(gl.TEXTURE0+3);gl.bindTexture(gl.TEXTURE_2D,album);
 gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,data);gl.generateMipmap(gl.TEXTURE_2D);
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);
 if(aniso?.TEXTURE_MAX_ANISOTROPY_EXT)gl.texParameterf(gl.TEXTURE_2D,aniso.TEXTURE_MAX_ANISOTROPY_EXT,min(8,gl.getParameter(aniso.MAX_TEXTURE_MAX_ANISOTROPY_EXT)));
 atlasReady=true;dirty=true;data.width=1;
 if(!done.every(Boolean))hint('Some photo surfaces could not load in this browser')
 })}
 
 function render(sec){
 let boat=cruise(seaClock); let f=facing(p),cam=axes(f),lens=focal(),sun=suns[lightMode],lc=axes(mul(sun,-1));
 let shift=hypot(...sub(p.eye,prevEye))>.001||dot(prevFacing,f)<.9999997;
 if(shift)travel=sec;
 let inMotion=sec-travel<.19;
 let ratio=min(max(window.devicePixelRatio||1,1.08),2.15,sqrt((highDetail?(big?3600000:1800000):1540000)/(innerWidth*innerHeight)),maxSide/max(innerWidth,innerHeight));
 let w=Math.max(2,Math.round(innerWidth*ratio)),h=Math.max(2,Math.round(innerHeight*ratio));
 if(width0!==w||height0!==h)resize(w,h);
 let wy=follow==="boat"||p.eye[0]<-108?0:p.eye[0]<-53&&p.eye[2]>20?3.289:25.089;
 let mirEye=[p.eye[0],2*wy-p.eye[1],p.eye[2]],mirCam=cam.map((n,i)=>i%3===1?-n:n);
 nearOrigin=p.eye.map(x=>Math.round(x/6)*6);
 function use(pr,pass){
  let {a,u}=pr;gl.useProgram(a);gl.uniform3fv(u.eye,pass===3?mirEye:p.eye);gl.uniform3fv(u.sun,sun);gl.uniformMatrix3fv(u.cam,false,pass===3?mirCam:cam);gl.uniformMatrix3fv(u.lightCam,false,lc);gl.uniform2f(u.lens,lens*h/w,lens);
  gl.uniform2f(u.viewport,w,h);gl.uniform3fv(u.nearOrigin,nearOrigin);gl.uniform1f(u.volumeReady,volumeReady);gl.uniform1f(u.waterY,wy);
  for(let [n,v] of [['pass',pass],['setting',wedding?1:0],['light',lightMode],['shadows',0],['grain',1],['groundMap',2],['party',wedding?stage:-1],['album',3],['nearMap',4],['leaves',5],['skyVolume',6],['reflectedMap',7],['colTex',9],['zTex',10],['quality',highDetail?1:0]])gl.uniform1i(u[n],v);
  gl.uniform1f(u.mapped,mapped&&atlasReady?1:0);gl.uniform1f(u.time,sec);gl.uniform3fv(u.vessel,boat.cen);gl.uniform2f(u.bow,cos(boat.yaw),sin(boat.yaw));gl.uniform1i(u.afloat,0)
 }


 let partyKey=wedding?stage+'-'+attendees+'-'+floor(partyTime*24):'off';
 if(partyKey!==prevPeople){
 prevPeople=partyKey;let a=wedding?peopleMesh(stage,partyTime,attendees,true):null;
 if(wedding&&staticStage!==stage){
 let arr=propsCache[stage];staticSize=arr.length/10;staticStage=stage;
 gl.bindBuffer(gl.ARRAY_BUFFER,V.b);gl.bufferData(gl.ARRAY_BUFFER,arr,gl.STATIC_DRAW)
 }
 if(!wedding)floorMarks=[];peopleCount=a?a.length/10:0;
 if(a){gl.bindBuffer(gl.ARRAY_BUFFER,D.b);gl.bufferData(gl.ARRAY_BUFFER,a,gl.DYNAMIC_DRAW)}
 }
 const ranges=sections(wedding,stage);refreshGarden(wedding?stage:-1);
 function geo(pass){
  gl.bindVertexArray(M.a);
  if(pass===1||pass===2){
   for(let [x,y] of ranges)gl.drawArrays(gl.TRIANGLES,x/10,(y-x)/10)
  }else drawVisible(ranges,pass===3?mirEye:p.eye,pass===3?mirCam:cam,lens*h/w,lens,pass===3?wy-.012:-100);
  if(gardenCount){gl.bindVertexArray(bloomBuffer.a);gl.drawArrays(gl.TRIANGLES,0,gardenCount)}
 if(pass===0||pass===2||pass===3&&wy===0){
  let uni=(pass===2?depthProgram:mesh).u.afloat;
  gl.uniform1i(uni,1);gl.bindVertexArray(vesselBuffer.a);gl.drawArrays(gl.TRIANGLES,0,vesselCount);gl.uniform1i(uni,0)
 }

  if(wedding&&staticSize){gl.bindVertexArray(V.a);gl.drawArrays(gl.TRIANGLES,0,staticSize)}
  if(peopleCount){gl.bindVertexArray(D.a);gl.drawArrays(gl.TRIANGLES,0,peopleCount)}
  gl.bindVertexArray(M.a)
 }
 gl.disable(gl.BLEND);gl.enable(gl.DEPTH_TEST);gl.depthMask(true);gl.bindVertexArray(M.a);
 let anchor=nearOrigin.join('/');
 if(requestShadow||wedding&&peopleCount&&running&&sec-shadowTime>.25){
  gl.bindFramebuffer(gl.FRAMEBUFFER,frame);bind(0,null);gl.viewport(0,0,size,size);gl.clear(gl.DEPTH_BUFFER_BIT);use(depthProgram,1);geo(1);
  bind(0,depth);shadowTime=sec;oldAnchor='';
 }
 if((follow==="boat"&&running)||anchor!==oldAnchor||requestShadow||wedding&&peopleCount&&running&&sec-nearWait>.11){
  gl.bindFramebuffer(gl.FRAMEBUFFER,localFrame);bind(4,null);gl.viewport(0,0,nearSize,nearSize);gl.clear(gl.DEPTH_BUFFER_BIT);use(depthProgram,2);geo(2);
  bind(4,closeDepth);oldAnchor=anchor;nearWait=sec
 }
 let newToken=[follow,lightMode,wy,stage,wedding,attendees,mapped,atlasReady].join('/');
 if((wy===0&&running)||shift||requestShadow||newToken!==mirrorToken||wedding&&peopleCount&&running&&sec-mirrorTime>.105){
  gl.bindFramebuffer(gl.FRAMEBUFFER,mirror);bind(7,leafTexture);gl.viewport(0,0,rw,rh);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
  if(p.eye[1]>wy-.02&&p.eye[1]<wy+100){use(mesh,3);geo(3)}
  gl.bindFramebuffer(gl.FRAMEBUFFER,null);mip(7,refl);mirrorToken=newToken;mirrorTime=sec
 }
 requestShadow=false;prevEye=p.eye.slice();prevFacing=f;
 gl.bindFramebuffer(gl.FRAMEBUFFER,scene);gl.viewport(0,0,w,h);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);gl.disable(gl.DEPTH_TEST);use(skyProgram,0);gl.drawArrays(gl.TRIANGLES,0,3);gl.enable(gl.DEPTH_TEST);use(mesh,0);geo(0);
 gl.bindVertexArray(S.a);use(sp,0);
 if(!prevF.length||dot(prevF,f)<.99996||prevOn!==cloudLength(wedding,stage)){gl.bindBuffer(gl.ARRAY_BUFFER,S.b);gl.bufferSubData(gl.ARRAY_BUFFER,0,sortScene(p.eye,f,wedding,stage));prevF=f;prevOn=cloudLength(wedding,stage)}
 gl.depthMask(false);gl.enable(gl.BLEND);gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);gl.drawArraysInstanced(gl.TRIANGLE_STRIP,0,4,cloudLength(wedding,stage)/10);gl.depthMask(true);gl.disable(gl.BLEND);
 gl.bindFramebuffer(gl.FRAMEBUFFER,null);mip(9,sceneColor);gl.disable(gl.DEPTH_TEST);use(post,0);gl.bindVertexArray(M.a);gl.drawArrays(gl.TRIANGLES,0,3);
 }
 return render
}

function focal(){if(follow)return lensFollow();return (mode==='orbit'?1.93:(track[stopID][6]||1.68))*min(1,max(.55,innerWidth/innerHeight*1.05))}
function groundAt(x,z,y){
 let h=alt(x,z),d=2;
 for(let a of pads){let t=dist(x,z,a);if(t<=.05){h=a[1];d=-.3}}
 for(let a of paths){if(abs(x-a[0][0])+abs(z-a[0][2])>15)continue;let [t,H]=nearest(x,z,a);if(t<d&&abs(y-H)<2.1){h=t<=.23?H:mix(H,h,sm(.23,1.39,t));d=t}}
 return h
}
function step(dx,dz){
 function move(x,z){let y=p.eye[1]-1.65,h=groundAt(x,z,y);
 if(h<.27||abs(h-y)>.62||x>51||z< -78||z>94||x< -113)return;
 for(let b of blocks){if(b[6]&&!wedding)continue;if(dist(x,z,b)<.15&&dist(p.eye[0],p.eye[2],b)>=dist(x,z,b))return}
 if(wedding&&stage===4){let [u,v]=local(x,z,[3,H,0,hotelA]);if(abs(u+.42)<1.29&&abs(v+15.58)<.57)return}
 if(wedding&&stage===1){let [u,v]=local(x,z,[3,H,0,hotelA]);if(pods.some(([a,b])=>hypot(a-u,b-v)<.51))return}
 p.eye=[x,h+1.65,z]}
 move(p.eye[0]+dx,p.eye[2]);move(p.eye[0],p.eye[2]+dz)
}
function orbit(){p.eye=sub(p.target,mul(facing(p),p.d))}
const nameLight=['Daylight','Golden hour','Dusk'];
let glRender=null;
const reduced=matchMedia('(prefers-reduced-motion: reduce)').matches;
const photo=(id)=>photos[id];
const photos={"9":weddingData[4],"10":weddingData[5],"12":weddingData[6],"13":weddingData[7],"28":weddingData[8],"29":weddingData[9],"37":weddingData[10],"39":weddingData[11],"42":weddingData[12],"56":weddingData[13],"58":weddingData[14],"60":weddingData[15],"61":weddingData[16],"62":weddingData[17],"63":weddingData[18],"64":weddingData[19],"65":weddingData[20],"69":weddingData[21],"70":weddingData[22],"72":weddingData[23],"73":weddingData[24],"75":weddingData[25],"77":weddingData[26],"85":weddingData[27],"88":weddingData[28],"93":weddingData[29],"94":weddingData[30],"96":weddingData[31],"99":weddingData[32],"104":weddingData[33],"107":weddingData[34],"110":weddingData[35],"119":weddingData[36],"128":weddingData[37],"129":weddingData[38],"130":weddingData[39],"132":weddingData[40],"134":weddingData[41],"136":weddingData[42],"137":weddingData[43],"141":weddingData[44],"144":weddingData[45],"146":weddingData[46]};
function hint(s){$('toast').textContent=s;$('toast').classList.add('on');clearTimeout(hintEnd);hintEnd=setTimeout(()=>$('toast').classList.remove('on'),3300)}
const buttons={above:0,drinks:2,vows:5,grand:16,upperDJ:19};
running=!reduced;
function showInfo(){
 const hero=follow==='host',ship=follow==='boat';
 let title=track[stopID][0],tag=track[stopID][1];
 if(shotNames[stopID])[title,tag]=shotNames[stopID];
 if(hero){title='The newlyweds';tag='St. Anthony’s  /  The aisle'}
 if(ship){title='The flower yacht';tag='Off the coast  /  46 metres'}
 if(tour)tag='Guided walk  /  '+tag;
 if(document.body.classList.contains('still')){tag='Photo mode  /  WebGL 2 unavailable';title=track[stopID][0]}
 cueMusic();$('loc').textContent=title;$('tag').textContent=tag;
 document.body.classList.toggle('free',!follow&&mode==='fly');document.body.classList.toggle('walking',!follow&&mode!=='orbit'&&!tour);
 $('follow').setAttribute('aria-pressed',String(hero));$('follow').querySelector('span').textContent=hero?'Stop following':'Follow the groom';
 $('yacht').setAttribute('aria-pressed',String(ship));
 for(const [id,index] of Object.entries(buttons)){
   let same=index===stopID||index>0&&settingFor(index)===settingFor(stopID);
   $(id).setAttribute('aria-pressed',String(!follow&&!tour&&same))
 }
 $('options').title='More options';$('light').textContent=nameLight[lightMode]+' ↻';
 $('motion').textContent=running?'Pause motion':'Resume motion';$('auto').textContent=tour?'Stop walk':'Guided walk';
 $('trail').hidden=!tour;
 $('help').textContent=follow?'Drag to orbit. Pinch or scroll for a closer view. Press Escape to return.':mode==='orbit'?'Drag to rotate. Select a pin or scroll to zoom.':'Drag to look around. Scroll to move. Fly with WASD, E and Q.';
 document.querySelectorAll('.location').forEach((a,i)=>a.classList.toggle('active',sequence[i]===stopID&&!follow));
 if(mode!=='orbit')for(let {b} of pins)b.hidden=true;
 dirty=true;
}
const shotNames={0:['The estate','Livadia  /  West coast'],2:['Welcome drinks','Infinity pool  /  45 guests'],5:['The ceremony','St. Anthony’s  /  45 seats'],16:['Dinner by the sea','Grand dinner  /  45 seats'],19:['After hours','Poolside  /  DJ set'],13:['The shoreline','Sea access  /  Rocky cove']};
function stopTour(){if(tour){tour=false;mode=free?'fly':'walk';showInfo()}}
function switchStage(k){place(k===5?16:k===6?19:eventView[k])}
function place(i,animate=true){
 closePanel();follow='';lastPose=null;tour=false;trail=0;free=true;stopID=(i+track.length)%track.length;mode=stopID?'fly':'orbit';
 const k=settingFor(stopID);
 if(k!==undefined){wedding=true;stage=k;lightMode=([4,6].includes(k)?2:k===0?0:1);partyTime=0}
 else if(!stopID){wedding=true;stage=5;lightMode=0}
 else if(stopID>=24){wedding=false;stage=0;lightMode=0}
 else{wedding=true;stage=5;lightMode=stopID===1?1:0}
 if(k===2||k===0)cameoTime=0;
 let t=track[stopID],dest=pose(t[2],t[3]);
 if(animate&&glRender&&!reduced){blend={since:performance.now(),dest};$('fade').classList.add('go')}
 else{p=dest;blend=null;$('fade').classList.remove('go')}
 if(!glRender)$('fallback').src=photo(t[4][0]);
 requestShadow=true;showInfo()
}

function hideSettings(){$('popover').hidden=true;$('options').setAttribute('aria-expanded','false')}
function closePanel(){hideSettings();opened='';$('overlay').hidden=true;for(let s of ['plan','gallery','guide','locations'])$(s).hidden=true;keys={};joy=[0,0];pressed.clear();dirty=true}
function panel(id){closePanel();opened=id;$(id).hidden=false;$('overlay').hidden=false;$(id).scrollTop=0;$('close').focus({preventScroll:true});if(id==='gallery'){selectedPhoto=0;updateGallery()}if(id==='plan'){const was=wedding;wedding=true;try{planDraw(stage)}finally{wedding=was}}}


function updateGallery(){
 let [n,tag,,,ids,desc]=track[stopID];selectedPhoto=(selectedPhoto+ids.length)%ids.length;
 $('fphoto').src=photo(ids[selectedPhoto]);$('fphoto').alt=n+' · reference '+(selectedPhoto+1);
 $('pname').textContent=n;$('pdesc').textContent=desc;$('pcounter').textContent=(selectedPhoto+1)+' / '+ids.length;
 $('psource').textContent=ids[selectedPhoto]>=58?'The Leading Hotels of the World':'The Revery Crete';$('psource').href=ids[selectedPhoto]>=58?'https://www.lhw.com/hotel/The-Revery-Livadia-Greece':('https://www.thereverycrete.com/'+([9,10,12].includes(ids[selectedPhoto])?'events':stopID>=9?'stay':'about'));
 $('thumbs').innerHTML='';ids.forEach((v,i)=>{let b=document.createElement('button');b.className=i===selectedPhoto?'sel':'';b.innerHTML='<img alt="Reference '+(i+1)+'" src="'+photo(v)+'">';b.onclick=()=>{selectedPhoto=i;updateGallery()};$('thumbs').append(b)})
}
function toggleWalk(){
 if(tour){stopTour();return}
 closePanel();follow='';lastPose=null;partyTime=cameoTime=trail=0;stage=0;wedding=true;
 requestShadow=true;tour=true;mode='walk';blend=null;$('fade').classList.remove('go');tourYaw=tourPitch=0;lightMode=1;showInfo()
}
function motionChange(){running=!running;showInfo()}
function setupUI(){
 $('player').onplay=$('player').onpause=setMusic;
 $('music').onclick=toggleMusic;
 $('follow').onclick=()=>lockCamera('host');$('yacht').onclick=()=>lockCamera('boat');
 $('options').onclick=()=>{let on=$('popover').hidden;$('popover').hidden=!on;$('options').setAttribute('aria-expanded',String(on))};
 $('volume').oninput=e=>$('player').volume=(+e.target.value/100)*(musicForView()?.86:1);
 for(let [key,id] of [['KeyQ','descend'],['KeyE','ascend']]){
 let b=$(id);b.onpointerdown=e=>{e.preventDefault();b.setPointerCapture(e.pointerId);keys[key]=1};
 b.onlostpointercapture=b.onpointercancel=b.onpointerup=()=>delete keys[key]
 }
 $('layout').onclick=()=>panel('plan');
 for(let [key,index] of Object.entries(buttons))$(key).onclick=()=>place(index);
 $('shore').onclick=()=>place(13);$('auto').onclick=toggleWalk;
 $('motion').onclick=motionChange;
 for(let [k,i] of Object.entries({close:'close',pprev:'left',pnext:'right'}))$(k).innerHTML=icon(i);
 for(let i of sequence){
 let t=track[i],b=document.createElement('button');b.className='location';b.innerHTML='<img alt="" src="'+photo(t[4][0])+'"><div><small>'+t[1]+'</small><span>'+t[0]+'</span></div>'+icon('right');b.onclick=()=>place(i);$('places').append(b)}
 for(let [i,name,point] of [[5,'Chapel',chapel(0,0,4.42)],[13,'Sea',[-114,.6,60]],[8,'Cove',bio],[16,'Dinner',hotel(-12,-7,1)],[3,'Fílema',hotel(6.6,15,4)],[7,'Pavilions',[-20,12,44]],[9,'Villa',[-35,32,-53]],[1,'Arrival',hotel(17,0,1.5)],[10,'Suites',[9,28,-52]]]){
 let b=document.createElement('button');b.className='pin'+(i===5?' special':'');b.innerHTML='<span>'+name+'</span><i></i>';b.onclick=()=>place(i);$('pins').append(b);pins.push({b,point,i})}
 $('menu').onclick=()=>panel('locations');$('info').onclick=()=>panel('guide');
 $('photo').onclick=()=>panel('gallery');$('pnext').onclick=()=>{selectedPhoto++;updateGallery()};$('pprev').onclick=()=>{selectedPhoto--;updateGallery()};
 $('overlay').onclick=e=>{if(e.target===$('overlay'))closePanel()};$('close').onclick=closePanel;
 $('home').onclick=()=>place(16);
 $('light').onclick=()=>{lightMode=(lightMode+1)%3;requestShadow=true;showInfo();hint(nameLight[lightMode])};
 $('full').onclick=async()=>{try{if(document.fullscreenElement)await document.exitFullscreen();else if(document.documentElement.requestFullscreen)await document.documentElement.requestFullscreen();else document.body.classList.toggle('clean')}catch{document.body.classList.toggle('clean')}};
 $('restore').onclick=$('clean').onclick=()=>{hideSettings();document.body.classList.toggle('clean')};
 document.addEventListener('pointerdown',e=>{if(!e.target.closest('#popover,#options'))hideSettings()});
 $('popover').addEventListener('click',e=>{let b=e.target.closest('button');if(b&&!['light','motion'].includes(b.id))hideSettings()});
 place(16,false)
}
function marks(){
 if(mode!=='orbit')return;
 let cam=axes(facing(p)),f=innerHeight*focal()/2,occupied=[];
 for(let {b,point,i} of pins){let d=sub(point,p.eye),v=dot(d,cam.slice(6)),X=innerWidth/2+dot(d,cam)*f/v,Y=innerHeight/2-dot(d,cam.slice(3))*f/v;
 let hide=v<.5||X<46||X>innerWidth-46||Y<105||Y>innerHeight-115||occupied.some(([a,c])=>abs(a-X)<(i===7?105:82)&&abs(c-Y)<50);
 b.hidden=hide;if(!hide){b.style.left=X+'px';b.style.top=Y+'px';occupied.push([X,Y])}}
}


const route=smoothRoute(itinerary,10),arcLengths=[0];
for(let i=1;i<route.length;i++)arcLengths.push(arcLengths[i-1]+hypot(...sub(route[i],route[i-1])));
const totalDist=arcLengths.at(-1),nearArc=pos=>arcLengths[route.reduce((a,b,i)=>hypot(...sub(b,pos))<hypot(...sub(route[a],pos))?i:a,0)],doorArc=nearArc(chapel(0,1.99)),deckArc=nearArc(hotel(-4.38,0)),bendArc=nearArc([-46,21,-4]),aisleArc=nearArc(chapel(0,9.67));
function along(x){let i=1;while(i<arcLengths.length-1&&x>arcLengths[i])i++;
 return lerp(route[i-1],route[i],cl((x-arcLengths[i-1])/(arcLengths[i]-arcLengths[i-1]||1)))}
let tourYaw=0,tourPitch=0,turn=(a,b)=>atan2(sin(b-a),cos(b-a)),lastRender=0,holdAtChapel=0;
function guided(dt){
 let u=trail,slowing=abs(u-doorArc)<11,sp=slowing?1.44:abs(u-deckArc)<7?1.82:4.08;
 if(u===0)holdAtChapel=0;
 if(u>=doorArc-.18&&holdAtChapel<3.6){holdAtChapel+=dt}
 else trail=min(totalDist,u+sp*dt);
 let pos=along(trail),look=along(trail+2.7),v=sub(look,pos),angle=atan2(v[0],-v[2]);
 if(holdAtChapel>0&&holdAtChapel<3.6)angle=-ca-PI*sm(1,3.54,holdAtChapel);
 let id=trail<deckArc-4?1:trail<deckArc+19?2:trail<aisleArc-12?4:trail<doorArc-.45||holdAtChapel<1.6?5:trail<doorArc+9?6:trail>totalDist-19?13:8;
 if(id!==stopID){stopID=id;showInfo()}
 let targetPitch=cl(atan2(v[1],hypot(v[0],v[2]))*.72-.057,-.46,.17);
 if(id===5)targetPitch=.012;
 if(id===13&&trail>totalDist-5){angle=-1.52;targetPitch=-.185}
 p.eye=plus(pos,[0,1.65,0]);p.yaw+=turn(p.yaw,angle+tourYaw)*(u===0?1:1-exp(-dt*5.2));
 p.pitch=mix(p.pitch,targetPitch+tourPitch,1-exp(-dt*4.8));
 if(!pressed.size){tourYaw*=exp(-dt*.82);tourPitch*=exp(-dt*.82)}
 $('progress').style.width=100*trail/totalDist+'%';if(trail>=totalDist){stopTour();hint('End of the walk · Explore the cove freely')}
 dirty=true
}
function zoom(f){if(follow){followDist=cl(followDist*f,follow==="boat"?.27:.42,2.4);p=followPose();dirty=true;return}if(mode==='fly'){p.eye=plus(p.eye,mul(facing(p),cl(3.2*(1-f),-1.6,1.6)));dirty=true}else if(mode==='orbit'){p.d=cl(p.d*f,33,328);orbit();dirty=true}}
function onKey(e){
 if(e.ctrlKey||e.metaKey||e.altKey)return;
 if(e.code==='Escape'){
  if(opened)closePanel();else if(!$('popover').hidden)hideSettings();else if(document.body.classList.contains('clean'))document.body.classList.remove('clean');else if(follow)returnToView();else if(tour)stopTour();else place(0);return
 }
 if(opened){if(opened==='gallery'&&['ArrowLeft','ArrowRight'].includes(e.code)){selectedPhoto+=e.code==='ArrowRight'?1:-1;updateGallery()}return}
 if(e.target?.tagName==='INPUT'&&e.code.startsWith('Arrow'))return;
 if(['KeyE','KeyQ','KeyW','KeyS','KeyA','KeyD','ArrowUp','ArrowDown','ArrowLeft','ArrowRight','ShiftLeft','ShiftRight'].includes(e.code)){
  e.preventDefault();stopTour();if(follow){follow='';lastPose=null;showInfo()}keys[e.code]=1;dirty=true
 }
 if(e.repeat)return;
 if(e.code==='Space'&&e.target?.tagName!=='BUTTON'){e.preventDefault();motionChange()}
 let index='1234567890'.indexOf(e.key);if(index>=0)place(index);
 if(e.code==='KeyR'){if(follow){followDist=1;crane=azimuth=0;dirty=true}else place(stopID)}
 for(let [key,id] of Object.entries({G:'follow',Y:'yacht',M:'menu',P:'photo',H:'clean',L:'light',C:'vows',T:'auto'}))if(e.code==='Key'+key)$(id).click()
}

function interact(){
 window.addEventListener('keydown',onKey);window.addEventListener('keyup',e=>delete keys[e.code]);window.addEventListener('blur',()=>{keys={};pressed.clear();joy=[0,0]});
 window.addEventListener('resize',()=>{dirty=true});
 canvas.addEventListener('pointerdown',e=>{hideSettings();canvas.setPointerCapture(e.pointerId);pressed.set(e.pointerId,[e.clientX,e.clientY]);e.preventDefault()});
 for(let ev of ['pointerup','pointercancel','lostpointercapture'])canvas.addEventListener(ev,e=>pressed.delete(e.pointerId));
 canvas.addEventListener('pointermove',e=>{
 let u=pressed.get(e.pointerId);if(!u)return;
 let [x,y]=[e.clientX,e.clientY],dx=x-u[0],dy=y-u[1];pressed.set(e.pointerId,[x,y]);
 if(pressed.size>1){let v=[...pressed.entries()].find(([k])=>k!==e.pointerId)[1];zoom(hypot(...sub(u,v))/max(1,hypot(x-v[0],y-v[1])));return}
 if(follow){azimuth-=dx*.006;crane+=dy*.004;crane=cl(crane,follow==="boat"?-.13:-.39,1.19);p=followPose()}else if(tour){tourYaw-=dx*.004;tourPitch=cl(tourPitch+dy*.004,-.82,.91)}
 else if(mode==='orbit'){p.yaw+=dx*.0052;p.pitch=cl(p.pitch+dy*.0043,-1.54,-.205);orbit()}
 else{p.yaw-=dx*.0041;p.pitch=cl(p.pitch+dy*.0041,-1.559,1.559)}
 dirty=true});
 canvas.addEventListener('wheel',e=>{e.preventDefault();if(follow||mode==='orbit')zoom(exp(cl(e.deltaY*.0012,-.48,.48)));else if(!tour){let f=cl(-e.deltaY*.006,-.4,.4);if(mode==='fly')p.eye=plus(p.eye,mul(facing(p),f*1.65));else step(f*sin(p.yaw),-f*cos(p.yaw));dirty=true}},{passive:false});
 let joyEl=$('joy');
 let joystick=e=>{let b=joyEl.getBoundingClientRect(),x=e.clientX-b.left-b.width/2,y=e.clientY-b.top-b.height/2,r=max(28,hypot(x,y));joy=[x/r,-y/r];$('nub').style.transform='translate('+joy[0]*28+'px,'+(-joy[1]*28)+'px)'};
 joyEl.onpointerdown=e=>{joyEl.setPointerCapture(e.pointerId);joystick(e)};
 joyEl.onpointermove=e=>{if(joyEl.hasPointerCapture(e.pointerId))joystick(e)};
 joyEl.onlostpointercapture=()=>{joy=[0,0];$('nub').style.transform=''};
 canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();glRender=null;showFallback()});
 canvas.addEventListener('webglcontextrestored',()=>location.reload())
}
function tick(now){
 let dt=cl((now-lastTime)/1000,0,.086);lastTime=now;
 if(blend&&now-blend.since>145){p=blend.dest;blend=null;dirty=true;$('fade').classList.remove('go')}
 if(!opened){
 if(tour)guided(dt);if(running){if(wedding&&attendees)partyTime+=dt;seaClock+=dt;cameoTime+=dt}if(follow){p=followPose();if(running&&now-lastRender>27)dirty=true}
 let f=Number(!!(keys.KeyW||keys.ArrowUp))-Number(!!(keys.KeyS||keys.ArrowDown))+joy[1],s=Number(!!(keys.KeyD||keys.ArrowRight))-Number(!!(keys.KeyA||keys.ArrowLeft))+joy[0];
 let v=Number(!!keys.KeyE)-Number(!!keys.KeyQ);
 if(mode==='fly'&&(f||s||v)){
 let d=dt*(keys.ShiftLeft||keys.ShiftRight?17:3.72)/max(1,hypot(f,s,v));
 let motion=plus(mul(facing(p),f),[s*cos(p.yaw),v,s*sin(p.yaw)]);p.eye=plus(p.eye,mul(motion,d));dirty=true
 }else if(f||s){let d=dt*(keys.ShiftLeft||keys.ShiftRight?6.55:2.86)/max(1,hypot(f,s));
 if(mode==='walk'){let n=ceil(d/.08)||1;for(let i=0;i<n;i++)step(d/n*(f*sin(p.yaw)+s*cos(p.yaw)),d/n*(-f*cos(p.yaw)+s*sin(p.yaw)))}
 else {p.yaw+=s*dt*.87;zoom(exp(-f*dt*.8))}dirty=true}
 if(glRender&&(dirty||running&&wedding&&attendees&&now-lastRender>38||!reduced&&now-lastRender>90)){
 glRender(now/1000);if(mode==="orbit"&&dirty)marks();dirty=false;lastRender=now}
 }
 requestAnimationFrame(tick)
}
function showFallback(){follow='';document.body.classList.add('still');$('fallback').src=photo(track[stopID][4][0]);showInfo()}
setupUI();interact();
try{glRender=initGL();glRender(0);marks();requestAnimationFrame(tick)}
catch(e){console.error(e);glRender=null;showFallback()}
$('loading').hidden=true;

})();
;
 weddingData=null;