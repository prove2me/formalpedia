-- Prove2me | solution 1 for DynApproxIdx.Main.native_anchor_prefix_key_comparison
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:56:21.449779+00:00
-- url     : https://prove2.me/submissions/bb30c740-be36-43aa-ad72-cc3136a68970

import Definitions.hex_e0.hex_b9.Def_DynApproxIdx_Main_NativeAnchorKeyCompare
import Theorems.hex_dc.hex_6c.Thm_DynApproxIdx_Main_native_persistent_bounded_lce
import Theorems.hex_db.hex_38.Thm_DynApproxIdx_Main_native_persistent_bounded_lcs
import Theorems.hex_de.hex_30.Thm_DynApproxIdx_Main_native_raw_symbol_at_ordinal
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeAnchorKeyCompare DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeOrderedLookup DynApproxIdx.Main.NumericParsePass DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.NativeLiteralSliceEqual
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem plainSize (back:Bool) (x:List ℕ) {p n:ℕ} (h:endpoint back x.length p n):
    n ≤ (oriented back x p).length:=by cases back <;>simp [endpoint,oriented] at h ⊢ <;>omega
private theorem atOrdinal (back:Bool) (x:List ℕ) {p n d:ℕ} (ok:endpoint back x.length p n) (inside:d<n):
    x[NativeAnchorKeyCompare.ordinal back p d]?=((oriented back x p).take n)[d]? :=by
  cases back with
  | false=>simp [oriented,NativeAnchorKeyCompare.ordinal,List.getElem?_take,inside,List.getElem?_drop]
  | true=>
    have full:=plainSize true x ok
    simp only [endpoint,if_true] at ok
    have dsize:d<(x.take p).reverse.length:=inside.trans_le full
    have raw:p-d-1<x.length:=by omega
    simp only [oriented,NativeAnchorKeyCompare.ordinal,if_true,List.getElem?_take,inside,decide_true,ite_true,List.getElem?_eq_getElem raw,List.getElem?_eq_getElem dsize,
      List.getElem_reverse,List.length_take,Nat.min_eq_left ok.2,List.getElem_take]
    congr 2 <;>omega
private theorem lcpBound (a b:List ℕ):lcp a b ≤ min a.length b.length:=by
  induction a generalizing b with
  | nil=>simp [lcp]
  | cons x xs ih=>cases b with
    | nil=>simp [lcp]
    | cons y ys=>by_cases eq:x=y <;>simp [lcp,eq]<;>have:=ih ys <;>omega
private theorem clip (a b:List ℕ) (u v:ℕ):lcp (a.take u) (b.take v)=min (min u v) (lcp a b):=by
  induction u generalizing a b v with
  | zero=>simp [lcp]
  | succ u ih=>
    cases v with
    | zero=>cases a <;>simp [lcp]
    | succ v=>
      cases a with
      | nil=>simp [lcp]
      | cons x xs=>cases b with
        | nil=>simp [lcp]
        | cons y ys=>by_cases eq:x=y <;>simp [lcp,eq,ih]<;>omega
private theorem stripDrop (a b:List ℕ):GreedyPrefix.strip a b=(a.drop (lcp a b),b.drop (lcp a b)):=by
  induction a generalizing b with
  | nil=>simp [GreedyPrefix.strip,lcp]
  | cons x xs ih=>cases b with
    | nil=>simp [GreedyPrefix.strip,lcp]
    | cons y ys=>by_cases eq:x=y <;>simp [GreedyPrefix.strip,lcp,eq,ih,Nat.add_comm 1]
private theorem keyTest (strict:Bool) (a b:List ℕ) (d:ℕ) (common:d=lcp a b):
    testKey strict a b=(if a.length ≤ d then !strict else if b.length ≤ d then false else
      decide ((a[d]?).getD 0<(b[d]?).getD 0)):=by
  unfold testKey TerminalPrefixSearch.keyCmp;rw [stripDrop,←common]
  have dropA:(a.drop d)[0]?=a[d]?:=by simp
  have dropB:(b.drop d)[0]?=b[d]?:=by simp
  cases ha:a.drop d with
  | nil=>
    have bound:a.length ≤ d:=by simpa using List.drop_eq_nil_iff.mp ha
    simp [bound]
  | cons x xs=>
    have ab:d<a.length:=by have:=congrArg List.length ha;simp at this;omega
    have hx:a[d]?=some x:=by rw [←dropA,ha];rfl
    cases hb:b.drop d with
    | nil=>have bound:b.length ≤ d:=List.drop_eq_nil_iff.mp hb;simp [bound,ab.not_ge]
    | cons y ys=>
      have bb:d<b.length:=by have:=congrArg List.length hb;simp at this;omega
      have hy:b[d]?=some y:=by rw [←dropB,hb];rfl
      have ne:x≠y:=by
        intro eq
        have agree (a b:List ℕ):∀d,d ≤ lcp a b → lcp (a.drop d) (b.drop d)=lcp a b-d:=by
          intro d;induction d generalizing a b with
          | zero=>simp
          | succ d ih=>cases a with
            | nil=>simp [lcp]
            | cons x xs=>cases b with
              | nil=>simp [lcp]
              | cons y ys=>by_cases h:x=y <;>simp [lcp,h] <;>intro lim <;>rw [ih xs ys (by omega)] <;> omega
        have z:=agree a b d (by omega)
        rw [ha,hb,eq] at z;simp [lcp,←common] at z
      simp only [ab.not_ge,bb.not_ge,if_false,hx,hy,Option.getD_some]
      by_cases lt:x<y
      · rw [Nat.compare_eq_gt.mpr lt];simp [lt]
      · rw [Nat.compare_eq_lt.mpr (by omega : y<x)];simp [lt]
private theorem regFrame {R B top m m' p} (a : Bin) (ok : placed B R top m p a)
    (heap : ∀j,128≤j → j<top → m' j=m j) : placed B R top m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,cap,vals,fit⟩:=ok
    refine ⟨lo,cap,?_,fit⟩
    intro i;rw [heap _ (by omega) (by have hi:=i.isLt;omega),heap (p+5) (by omega) (by omega),heap (p+6) (by omega) (by omega)];exact vals i
  | fork ar a b ia ib =>
    obtain ⟨lo,cap,vals,ha,hb⟩:=ok
    have hl := heap (p+5) (by omega) (by omega)
    have hr := heap (p+6) (by omega) (by omega)
    refine ⟨lo,cap,?_,?_,?_⟩
    · intro i;rw [heap _ (by omega) (by have hi:=i.isLt;omega),hl,hr];exact vals i
    · rw [hl];exact ia ha
    · rw [hr];exact ib hb
private theorem transfer {R q:ℕ} {a:Document} {m m':ℕ→ℕ} (rep:Source R q a m) (frame:∀j,128 ≤ j → j<q → m' j=m j):Source R q a m':=by
  obtain ⟨rt,low,hi,tp,ln,small,inv,tree⟩:=rep
  refine ⟨rt,low,hi,tp,ln,small,?_,?_⟩
  · intro j x had
    have idx:j<a.names.length:=(List.getElem?_eq_some_iff.mp had).choose
    exact (frame _ (by omega) (by omega)).trans (inv j x had)
  · intro nonempty;obtain ⟨t,sz,spell,placed⟩:=tree nonempty
    exact ⟨t,sz,spell,regFrame t placed (fun j lo up=>frame j lo (up.trans_le tp))⟩
private theorem headerTransfer {p x y:ℕ} {a b:Document} {s t:NatState} (h:Header p x y a b s.mem)
    (fr:∀i,i ≤ 5 → t.mem (p+i)=s.mem (p+i)):Header p x y a b t.mem:=
  ⟨(fr 0 (by decide)).trans h.1,(fr 1 (by decide)).trans h.2.1,(fr 2 (by decide)).trans h.2.2.1,
   (fr 3 (by decide)).trans h.2.2.2.1,(fr 4 (by decide)).trans h.2.2.2.2.1,(fr 5 (by decide)).trans h.2.2.2.2.2⟩
private theorem loadField {p R v off:ℕ} (s:NatState) (p31:s.mem 31=p) (big:128 ≤ p) (pr:p<R) (or_:off<R)
    (mem:s.mem (p+off)=v) (small:v<R):(NativeAnchorKeyCompare.field off).eval s.mem=v ∧ (NativeAnchorKeyCompare.field off).small R s.mem:=by
  have addr:(reg 31+Expr.lit off).eval s.mem=p+off:=by change s.mem 31+off=p+off;rw [p31]
  have val:s.mem ((reg 31+Expr.lit off).eval s.mem)=v:=by rw [addr];exact mem
  exact ⟨val,⟨⟨Or.inl (by decide),p31 ▸ pr⟩,or_⟩,Or.inr (addr ▸ (by omega)),addr ▸ (mem ▸ small)⟩
private theorem assign {R r x:ℕ} {s:NatState} (e:Expr) (ok:e.eval s.mem=x ∧ e.small R s.mem):
    BEval R (.set r e) s 1 (s.put r x):=by rw [←ok.1];exact .set ok.2
private def rawFrame (j:ℕ):=j≠38 ∧ j≠39 ∧ j≠46 ∧ j≠48 ∧ j≠56
private theorem fetch (back:Bool) (raw:Document) (s:NatState) (R q p pos n d z slot sr:ℕ)
    (ql:128 ≤ q) (cap:q+19<R) (p31:s.mem 31=p) (pb:128 ≤ p) (pr:p+5<R) (which:slot ≤ 4)
    (root:s.mem (p+slot)=raw.root) (rb:s.mem (p+(slot+1))=raw.inverseBase) (rep:Source R q raw s.mem)
    (srLow:sr<38) (coord:s.mem sr=pos) (common:s.mem 22=d) (target:endpoint back raw.word.length pos n)
    (inside:d<n) (val:((oriented back raw.word pos).take n)[d]?=some z):
    ∃ k t,BEval R (readRaw back slot (reg sr)) s k t ∧ k ≤ 4*raw.height+6 ∧ t.mem 46=z ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀j,rawFrame j → t.mem j=s.mem j:=by
  let ord:=NativeAnchorKeyCompare.ordinal back pos d
  have entry:raw.word[ord]?=some z:=(atOrdinal back raw.word target inside).trans val
  have ixFit:ord<raw.word.length:=(List.getElem?_eq_some_iff.mp entry).choose
  obtain ⟨rootFit,low,upper,top,len,values,inverse,tree⟩:=rep
  have nonempty:raw.word≠[]:=by intro he;rw [he] at entry;simp at entry
  obtain ⟨tree,depth,spell,layout⟩:=tree nonempty
  have value:=values z (List.mem_of_getElem? entry)
  have coordFit:pos<R:=by cases back <;>simp [endpoint] at target <;>omega
  have dsmall:d<R:=by have:=plainSize back raw.word target;cases back <;>simp [oriented] at this <;>omega
  let a:=s.put 38 raw.root
  let b:=a.put 39 ord
  let v:=b.put 48 raw.inverseBase
  have first:BEval R (.set 38 (NativeAnchorKeyCompare.field slot)) s 1 a:=assign _ (loadField s p31 pb (by omega) (by omega) root rootFit)
  have aRead (j:ℕ) (ne:j≠38):a.mem j=s.mem j:=by simp [a,NatState.put,Function.update_of_ne ne]
  have aa:a.mem sr=pos:=(aRead sr (by omega)).trans coord
  have dd:a.mem 22=d:=(aRead _ (by decide)).trans common
  have idxExpr:(ix back (reg sr)).eval a.mem=ord ∧ (ix back (reg sr)).small R a.mem:=by
    have se:(reg sr).small R a.mem:=⟨Or.inl (by omega),aa ▸ coordFit⟩
    have de:(reg 22).small R a.mem:=⟨Or.inl (by decide),dd ▸ dsmall⟩
    cases back
    · exact ⟨by change a.mem sr+a.mem 22=pos+d;rw [aa,dd],se,de⟩
    · exact ⟨by change a.mem sr-a.mem 22-1=pos-d-1;rw [aa,dd],⟨se,de⟩,by change 1<R;omega⟩
  have second:BEval R (.set 39 (ix back (reg sr))) a 1 b:=assign _ idxExpr
  have br (j:ℕ) (ne:j≠38) (no:j≠39):b.mem j=s.mem j:=by simp [b,a,NatState.put,Function.update_of_ne no,Function.update_of_ne ne]
  have rb':b.mem (p+(slot+1))=raw.inverseBase:=(br _ (by omega) (by omega)).trans rb
  have third:BEval R (.set 48 (NativeAnchorKeyCompare.field (slot+1))) b 1 v:=assign _ (loadField (R:=R) b ((br _ (by decide) (by decide)).trans p31) pb (by omega) (by omega) rb' (by omega))
  have vv (j:ℕ) (a1:j≠38) (a2:j≠39) (a3:j≠48):v.mem j=s.mem j:=by simp [v,b,a,NatState.put,Function.update_of_ne a3,Function.update_of_ne a2,Function.update_of_ne a1]
  have high (j:ℕ) (ge:128 ≤ j):v.mem j=s.mem j:=vv _ (by omega) (by omega) (by omega)
  have rx:v.mem 38=raw.root:=by simp [v,b,a,NatState.put]
  have ri:v.mem 39=ord:=by simp [v,b,NatState.put]
  have r48:v.mem 48=raw.inverseBase:=by simp [v,NatState.put]
  obtain ⟨k,t,time,path,inp,out,_,_,found,frame⟩:=native_raw_symbol_at_ordinal.2.1 R raw.radix raw.top raw.root ord raw.inverseBase z tree v raw.names raw.word
    (by omega) spell len entry value rx ri r48 low (by omega) (fun j x h=>(high _ (by omega)).trans (inverse j x h)) (regFrame tree layout (fun j ge _=>high j ge))
  exact ⟨1+(1+(1+(k+0))),t,.seq first (.seq second (.seq third (.seq path (.skip _)))),by omega,found,inp,out,
    fun j a=>(frame j a.1 a.2.1 a.2.2.1 a.2.2.2.2).trans (vv j a.1 a.2.1 a.2.2.2.1)⟩
private def finalCells:Finset ℕ:={7,22,38,39,46,48,56}
private theorem fint (back strict:Bool) (a b:Document) (s:NatState) (R q p posA posB x y d:ℕ)
    (ql:128 ≤ q) (cap:q+19<R) (p31:s.mem 31=p) (pb:128 ≤ p) (pr:p+5<R)
    (hdr:Header p x y a b s.mem) (A:Source R q a s.mem) (B:Source R q b s.mem)
    (ca:s.mem 19=posA) (cb:s.mem 20=posB) (r22:s.mem 22=d) (dFit:d<R)
    (sa:endpoint back a.word.length posA x) (sb:endpoint back b.word.length posB y)
    (common:d=min (min x y) (lcp (oriented back a.word posA) (oriented back b.word posB))):
    let pa:=(oriented back a.word posA).take x
    let kb:=(oriented back b.word posB).take y
    ∃ k t,BEval R (finish back strict) s k t ∧ k ≤ 4*(a.height+b.height)+17 ∧
      t.mem 22=(if testKey strict pa kb then 1 else 0) ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀j,j∉finalCells → t.mem j=s.mem j:=by
  intro pa kb
  have ap:=plainSize back a.word sa
  have bp:=plainSize back b.word sb
  have px:pa.length=x:=by simp [pa,Nat.min_eq_left ap]
  have ky:kb.length=y:=by simp [kb,Nat.min_eq_left bp]
  have szA:=A.2.2.2.2.1
  have szB:=B.2.2.2.2.1
  have xsmall:x<R:=by cases back <;>simp [endpoint] at sa <;>omega
  have ysmall:y<R:=by cases back <;>simp [endpoint] at sb <;>omega
  have dsmall:(reg 22).small R s.mem:=⟨Or.inl (by decide),r22 ▸ dFit⟩
  have xv:=loadField (R:=R) s p31 pb (by omega) (by omega : 0<R) hdr.1 xsmall
  have yv:=loadField (R:=R) s p31 pb (by omega) (by omega : 1<R) hdr.2.1 ysmall
  have test:=keyTest strict pa kb d (by simpa only [pa,kb,clip] using common)
  rw [px,ky] at test
  by_cases small:d<x
  · have yes:(reg 22).eval s.mem<(NativeAnchorKeyCompare.field 0).eval s.mem:=by change s.mem 22<_;rw [r22,xv.1];exact small
    by_cases small':d<y
    · have yes':(reg 22).eval s.mem<(NativeAnchorKeyCompare.field 1).eval s.mem:=by change s.mem 22<_;rw [r22,yv.1];exact small'
      let va:=pa[d]'(by omega)
      let vb:=kb[d]'(by omega)
      have getA:pa[d]?=some va:=List.getElem?_eq_getElem (by omega)
      have getB:kb[d]?=some vb:=List.getElem?_eq_getElem (by omega)
      obtain ⟨i,u,one,it,pick,ui,uo,fr⟩:=fetch back a s R q p posA x d va 2 19 ql cap p31 pb pr (by decide) hdr.2.2.1 hdr.2.2.2.1 A (by decide) ca r22 sa small getA
      let v:=u.put 7 va
      have char:BEval R (.set 7 (reg 46)) u 1 v:=by
        have inDoc:=List.mem_of_getElem? ((atOrdinal back a.word sa small).trans getA)
        exact assign (R:=R) (s:=u) (reg 46) ⟨pick,Or.inl (by decide),pick ▸ A.2.2.2.2.2.1 _ inDoc⟩
      have mem (j:ℕ) (hk:rawFrame j) (ne:j≠7):v.mem j=s.mem j:=by simpa [v,NatState.put,Function.update_of_ne ne] using fr j hk
      have hi (j:ℕ) (ge:128 ≤ j):v.mem j=s.mem j:=mem j (by unfold rawFrame;omega) (by omega)
      have second:=transfer B (fun j ge _=>hi j ge)
      have next:=headerTransfer hdr (fun i _=>hi _ (by omega))
      have keep (j:ℕ) (hg:j=31 ∨ j=20 ∨ j=22):v.mem j=s.mem j:=mem _ (by unfold rawFrame;omega) (by omega)
      obtain ⟨k,w,two,kt,found,wi,wo,fw⟩:=fetch back b v R q p posB y d vb 4 20 ql cap ((keep _ (by decide)).trans p31) pb pr (by decide)
        next.2.2.2.2.1 next.2.2.2.2.2 second (by decide) ((keep _ (by decide)).trans cb) ((keep _ (by decide)).trans r22) sb small' getB
      have lhs:w.mem 7=va:=(fw _ (by unfold rawFrame;decide)).trans (by simp [v,NatState.put])
      have vals:va<R ∧ vb<R:=⟨A.2.2.2.2.2.1 _ (List.mem_of_getElem? ((atOrdinal back a.word sa small).trans getA)),
        B.2.2.2.2.2.1 _ (List.mem_of_getElem? ((atOrdinal back b.word sb small').trans getB))⟩
      let bit:ℕ:=if va<vb then 1 else 0
      let t:=w.put 22 bit
      have check:(reg 7).small R w.mem ∧ (reg 46).small R w.mem:=⟨⟨Or.inl (by decide),lhs ▸ vals.1⟩,Or.inl (by decide),found ▸ vals.2⟩
      have branch:BEval R (.ifLt (reg 7) (reg 46) (.set 22 1) (.set 22 0)) w 2 t:=by
        by_cases hit:va<vb
        · have ev:bit=1:=if_pos hit
          change BEval _ _ _ _ (w.put 22 bit);rw [ev]
          exact .yes check (by change w.mem 7<w.mem 46;omega) (.set (by change 1<R;omega))
        · have ev:bit=0:=if_neg hit
          change BEval _ _ _ _ (w.put 22 bit);rw [ev]
          exact .no check (by change w.mem 46 ≤ w.mem 7;omega) (.set (by change 0<R;omega))
      have path:BEval R (finish back strict) s (1+(1+(i+(1+(k+(2+0)))))) t:=
        .yes ⟨dsmall,xv.2⟩ yes (.yes ⟨dsmall,yv.2⟩ yes' (.seq one (.seq char (.seq two (.seq branch (.skip _))))))
      refine ⟨_,t,path,by omega,?_,wi.trans ui,wo.trans uo,?_⟩
      · simp [t,NatState.put,test,small.not_ge,small'.not_ge,getA,getB,bit]
      · intro j h
        simp [finalCells] at h
        have r:rawFrame j:=by unfold rawFrame;tauto
        have ne:j≠22:=by tauto
        simpa [t,NatState.put,Function.update_of_ne ne] using (fw j r).trans (mem j r (by tauto))
    · have fail:(NativeAnchorKeyCompare.field 1).eval s.mem ≤ (reg 22).eval s.mem:=by change _ ≤ s.mem 22;rw [r22,yv.1];omega
      let t:=s.put 22 0
      have path:BEval R (finish back strict) s 3 t:=.yes ⟨dsmall,xv.2⟩ yes (.no ⟨dsmall,yv.2⟩ fail (.set (by change 0<R;omega)))
      exact ⟨3,t,path,by omega,by simp [t,NatState.put,test,small.not_ge,Nat.le_of_not_gt small'],rfl,rfl,fun j h=>by
        simp [finalCells] at h;simp [t,NatState.put,Function.update_of_ne (by tauto : j≠22)]⟩
  · have no:(NativeAnchorKeyCompare.field 0).eval s.mem ≤ (reg 22).eval s.mem:=by change _ ≤ s.mem 22;rw [r22,xv.1];omega
    let flag:ℕ:=if strict then 0 else 1
    let t:=s.put 22 flag
    have path:BEval R (finish back strict) s 2 t:=.no ⟨dsmall,xv.2⟩ no (.set (by change (if strict then 0 else 1)<R;split <;>omega))
    exact ⟨2,t,path,by omega,by cases strict <;>simp [t,flag,NatState.put,test,Nat.le_of_not_gt small],rfl,rfl,fun j h=>by
      simp [finalCells] at h;simp [t,NatState.put,Function.update_of_ne (by tauto : j≠22)]⟩
theorem solution (back strict:Bool) (a b:Document) (σ q h x y da db ta tb l r:ℕ)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (rs:List NativeLiteralSliceEqual.Round) (s:NatState)
    (ql:128 ≤ q) (headroom:q+19<cap σ) (ha:128 ≤ h) (hf:h+5<cap σ) (guard:∀i,i ≤ 5 → h+i<q+10 ∨ q+19 ≤ h+i)
    (daFit:da<cap σ) (dbFit:db<cap σ) (depth:rs.length<cap σ)
    (input:NativePersistentLCE.Inputs s da db q ta tb rs.length l r (min x y))
    (p31:s.mem 31=h) (hdr:Header h x y a b s.mem) (A:Source (cap σ) q a s.mem) (B:Source (cap σ) q b s.mem)
    (sa:endpoint back a.word.length l x) (sb:endpoint back b.word.length r y)
    (directory:Directory (cap σ) q ta tb name inv s.mem da db (a.word.map ParseSymbol.letter) (b.word.map ParseSymbol.letter) rs):
    let pa:=(oriented back a.word l).take x
    let kb:=(oriented back b.word r).take y
    ∃n v,BEval (cap σ) (prefixCmp back strict) s n v ∧ n ≤ NativePersistentLCE.work (min x y) rs+4*(a.height+b.height)+18 ∧
      v.mem 22=(if testKey strict pa kb then 1 else 0) ∧ v.mem 23=lcp pa kb ∧ v.input=s.input ∧ v.output=s.output ∧
      (∀j,j∉NativePersistentLCE.scratch → j∉([7,22,38,39,46,48,56]:List ℕ) → (j<q+10 ∨ q+19 ≤ j) → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*((prefixCmp back strict).degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc ((prefixCmp back strict).emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ ((prefixCmp back strict).emit.size+2)*n ∧ (run P ω st j).pc=pc+(prefixCmp back strict).emit.size ∧
          Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
          ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  intro pa kb
  let R:=RangeTree.RAM.cap σ
  let N:=min x y
  let d:=min N (lcp (oriented back a.word l) (oriented back b.word r))
  have ln:=A.2.2.2.2.1
  have xs:x<R:=by change x<RangeTree.RAM.cap σ;cases back <;>simp [endpoint] at sa <;>omega
  have nf:N<R:=lt_of_le_of_lt (min_le_left ..) xs
  have df:d<R:=lt_of_le_of_lt (min_le_left ..) nf
  have z:∃i u,i ≤ NativePersistentLCE.work N rs ∧ BEval R (if back then NativePersistentLCS.program else NativePersistentLCE.program) s i u ∧
      u.mem 22=d ∧ u.input=s.input ∧ u.output=s.output ∧ ∀j,j∉NativePersistentLCE.scratch → (j<q+10 ∨ q+19 ≤ j) → u.mem j=s.mem j:=by
    cases back
    · simp [endpoint] at sa sb
      exact native_persistent_bounded_lce.1.1 R q da db ta tb l r N name inv a.word b.word rs s ql headroom daFit dbFit depth nf
        (by dsimp only [N];omega) (by dsimp only [N];omega) directory input
    · simp [endpoint] at sa sb
      have args:NativePersistentLCS.Inputs s da db q ta tb rs.length l r N:=by cases input;constructor <;>assumption
      exact native_persistent_bounded_lcs.1.1 R q da db ta tb l r N name inv a.word b.word rs s ql headroom daFit dbFit depth nf
        ⟨by dsimp only [N];omega,sa.2⟩ ⟨by dsimp only [N];omega,sb.2⟩ directory args
  obtain ⟨i,u,it,run_,ans,ui,uo,fr⟩:=z
  have high (j:ℕ) (ge:128 ≤ j):j∉NativePersistentLCE.scratch:=by
    simp [NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,NativeLiteralSliceEqual.rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch];omega
  have onHeap (j:ℕ) (ge:128 ≤ j) (less:j<q):u.mem j=s.mem j:=fr j (high j ge) (Or.inl (by omega))
  have uh:=headerTransfer hdr (fun j hj=>fr _ (high _ (by omega)) (guard j hj))
  have savedReg (j:ℕ) (hj:j=19 ∨ j=20 ∨ j=31):u.mem j=s.mem j:=by
    apply fr
    · rcases hj with rfl|rfl|rfl <;>decide
    · left;omega
  let z:=u.put 23 d
  have move:BEval R (.set 23 (reg 22)) u 1 z:=assign (reg 22) ⟨ans,Or.inl (by decide),ans ▸ df⟩
  have stable (j:ℕ) (ne:j≠23):z.mem j=u.mem j:=by simp [z,NatState.put,Function.update_of_ne ne]
  have heapz (j:ℕ) (ge:128 ≤ j) (less:j<q):z.mem j=s.mem j:=(stable _ (by omega)).trans (onHeap j ge less)
  have readReg (j:ℕ) (hj:j=19 ∨ j=20 ∨ j=31):z.mem j=s.mem j:=(stable _ (by omega)).trans (savedReg j hj)
  have hd:=headerTransfer uh (fun j (_:j ≤ 5)=>stable _ (by omega))
  obtain ⟨k,v,tail,kt,result,vi,vo,frame⟩:=fint back strict a b z R q h l r x y d ql headroom ((readReg _ (by decide)).trans p31) ha hf hd
    (transfer A heapz) (transfer B heapz) ((readReg _ (by decide)).trans input.left) ((readReg _ (by decide)).trans input.right)
    ((stable _ (by decide)).trans ans) df sa sb rfl
  have path:BEval R (prefixCmp back strict) s (i+(1+k)) v:=.seq run_ (.seq move tail)
  refine ⟨_,v,path,by change i+(1+k) ≤ NativePersistentLCE.work N rs+4*(a.height+b.height)+18;omega,result,?_,vi.trans ui,vo.trans uo,?_,?_⟩
  · rw [frame 23 (by decide)];simp only [z,NatState.put,Function.update_self]
    exact (clip _ _ _ _).symm
  · intro j a b r
    have ne:j≠23:=by intro hit;subst j;exact a (by decide)
    exact (frame _ (by simpa [finalCells] using b)).trans ((stable _ ne).trans (fr _ a r))
  · intro w pc st P ω wide entry code start
    have raw:=native_raw_symbol_at_ordinal.2.2
    have fwd:=native_persistent_bounded_lce.1.2
    have rev:=native_persistent_bounded_lcs.1.2
    have room:(prefixCmp back strict).room:=by
      cases back <;> cases strict <;>
        dsimp only [prefixCmp,NativeAnchorKeyCompare.finish,decideLetters,readRaw,ix,NativeAnchorKeyCompare.field,cmds,Bool.false_eq_true,if_false,if_true,Cmd.room,Expr.need] <;>
        (repeat' first | exact raw | exact fwd | exact rev | apply And.intro | exact True.intro | decide)
    obtain ⟨j,time,pc',state,inside,peak⟩:=native_command_link _ room σ w wide s v _ path P ω pc st entry code start
    exact ⟨j,time,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
