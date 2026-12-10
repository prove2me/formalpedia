-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_raw_text_snapshot
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:34:19.924771+00:00
-- url     : https://prove2.me/submissions/1a0f230f-779e-45d8-bf82-1a3690fe6f9c

import Definitions.hex_12.hex_92.Def_DynApproxIdx_Main_NativeRawSnapshot
import Theorems.hex_de.hex_30.Thm_DynApproxIdx_Main_native_raw_symbol_at_ordinal

open DynApproxIdx.Main DynApproxIdx.Main.NativeRawSnapshot
open DynApproxIdx.Main.NativeLetterIngress (rootAt entries treeDepth inverseAt rawOrdinal depth)
open DynApproxIdx.Main.SignatureArena (Bin placed)
open DynApproxIdx.Main.NumericParsePass (spells)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000

private structure Frame (dst n : ℕ) (s d : NatState) : Prop where
  inp : d.input=s.input
  out : d.output=s.output
  mem : ∀j,j ∉ NativeRawSnapshot.scratch → (j < dst ∨ dst+n ≤ j) → d.mem j=s.mem j

private theorem Frame.id {dst n} (s : NatState) : Frame dst n s s := ⟨rfl,rfl,fun _ _ _=>rfl⟩
private theorem Frame.join {dst n s u d} (a : Frame dst n s u) (b : Frame dst n u d) : Frame dst n s d :=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j ex range=>(b.mem j ex range).trans (a.mem j ex range)⟩
private theorem Frame.reg {dst n s d} (f : Frame dst n s d) (low : 128 ≤ dst) (j : ℕ) (small : j < 64)
    (ex : j ∉ NativeRawSnapshot.scratch) : d.mem j=s.mem j :=
  f.mem j ex (Or.inl (by omega))
private theorem heapSlot {j : ℕ} (h : 128 ≤ j) : j ∉ NativeRawSnapshot.scratch := by
  simp [NativeRawSnapshot.scratch]
  omega

private theorem putFrame {dst n} (s : NatState) (x v : ℕ)
    (ok : x ∈ NativeRawSnapshot.scratch ∨ (dst ≤ x ∧ x < dst+n)) : Frame dst n s (s.put x v) := by
  refine ⟨rfl,rfl,fun j ex range=>?_⟩
  have ne : j≠x := by
    rintro rfl
    rcases ok with h | h
    · exact ex h
    · omega
  exact Function.update_of_ne ne _ _

private theorem carryPlaced {B R top : ℕ} {m n : ℕ→ℕ} (t : Bin) (p : ℕ)
    (valid : placed B R top m p t) (keep : ∀j,128 ≤ j → j < top → n j=m j) : placed B R top n p t := by
  induction t generalizing p with
  | tip k id =>
    rcases valid with ⟨lo,hi,values,ok⟩
    refine ⟨lo,hi,?_,ok⟩
    intro i
    rw [keep (p+i) (by omega) (by have := i.isLt;omega),keep (p+5) (by omega) (by omega),keep (p+6) (by omega) (by omega)]
    exact values i
  | fork ar a b ia ib =>
    rcases valid with ⟨lo,hi,values,x,y⟩
    have la:=keep (p+5) (by omega) (by omega)
    have lb:=keep (p+6) (by omega) (by omega)
    refine ⟨lo,hi,?_,?_⟩
    · intro i
      rw [keep (p+i) (by omega) (by have := i.isLt;omega),la,lb]
      exact values i
    · change placed B R top n (n (p+5)) a ∧ placed B R top n (n (p+6)) b
      exact ⟨la ▸ ia _ x,lb ▸ ib _ y⟩

private theorem carrySource {R B top root inv dst x names T s d} (source : Source R B top root inv dst x names T s)
    (f : Frame dst T.length s d) : Source R B top root inv dst x names T d := by
  refine ⟨source.ceiling,source.inverseLow,source.inverseHigh,source.imageLow,source.imageHigh,?_,
    source.spellsText,?_,source.letters,(f.reg source.imageLow 40 (by decide) (by decide)).trans source.ptr,
    (f.reg source.imageLow 48 (by decide) (by decide)).trans source.invReg,
    (f.reg source.imageLow 17 (by decide) (by decide)).trans source.image,
    (f.reg source.imageLow 2 (by decide) (by decide)).trans source.len⟩
  · cases x with
    | none => exact source.tree
    | some tree =>
      exact carryPlaced tree root source.tree (fun j lo hi=>f.mem j (heapSlot lo) (Or.inl (hi.trans_le source.ceiling)))
  · intro j a occurs
    have size : j < names.length := List.getElem?_eq_some_iff.mp occurs |>.choose
    have lo:=source.inverseLow
    have hi:=source.inverseHigh
    exact (f.mem (inv+j) (heapSlot (by omega)) (Or.inl (by omega))).trans (source.inverse j a occurs)

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s : NatState) (r : ℕ) {x : ℕ} (small : r < 64) (eq : s.mem r=x) (ok : x < R) :
    val R s (reg r) x := ⟨eq,Or.inl small,eq ▸ ok⟩
private theorem setVal {R r e s x} (ok : val R s e x) : BEval R (.set r e) s 1 (s.put r x) := by
  rw [←ok.1]
  exact .set ok.2

private theorem lookup {R B top root inv dst : ℕ} {tree : Bin} {names : List ParseSymbol} {T : List ℕ}
    (i a : ℕ) (s : NatState) (source : Source R B top root inv dst (some tree) names T s)
    (index : s.mem 3=i) (symbol : T[i]?=some a) (lt : i < T.length) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 4*depth tree+5 ∧ BEval R (.seq prepare rawOrdinal) s cost d ∧
      d.mem 46=a ∧ d.mem 3=i ∧ Frame dst T.length s d ∧ (∀j,128 ≤ j → d.mem j=s.mem j) := by
  have below := source.imageHigh
  have cover := source.ceiling
  have placedHere : placed B R top s.mem root tree := source.tree
  have rootFit : root < R := by
    have bound : root+13 ≤ top := by cases tree <;> exact placedHere.2.1
    omega
  let u:=s.put 38 root
  let v:=u.put 39 i
  have up : BEval R (.set 38 (reg 40)) s 1 u := setVal (vr s 40 (by decide) source.ptr rootFit)
  have vp : BEval R (.set 39 (reg 3)) u 1 v := setVal (vr u 3 (by decide) index (by omega))
  have af : Frame dst T.length s u := putFrame s 38 root (Or.inl (by decide))
  have bf : Frame dst T.length u v := putFrame u 39 i (Or.inl (by decide))
  have vf:=af.join bf
  have ready := carrySource source vf
  have aFit : a < R := source.letters a (List.mem_of_getElem? symbol)
  obtain ⟨j,d,jb,run,ip,ot,_,_,found,frame⟩:=native_raw_symbol_at_ordinal.2.1 R B top root i inv a tree v names T
    (by omega) ready.spellsText (by omega) symbol aFit (by simp [v,u,NatState.put]) (by simp [v,NatState.put])
    ready.invReg ready.inverseLow (by have := ready.inverseHigh;omega) ready.inverse ready.tree
  have df : Frame dst T.length v d := by
    refine ⟨ip,ot,fun q no _=>frame q ?_ ?_ ?_ ?_⟩
    all_goals rintro rfl;exact no (by decide)
  have keep : ∀j,128 ≤ j → d.mem j=s.mem j := by
    intro j hj
    exact (frame j (by omega) (by omega) (by omega) (by omega)).trans (by
      simp [v,u,NatState.put,Function.update_of_ne (by omega : j≠39),Function.update_of_ne (by omega : j≠38)])
  exact ⟨1+1+j,d,by omega,.seq (.seq up vp) run,found,
    (frame 3 (by decide) (by decide) (by decide) (by decide)).trans index,vf.join df,keep⟩

private theorem scan {R B top root inv dst : ℕ} {x : Option Bin} {names : List ParseSymbol} {T : List ℕ}
    (fuel i : ℕ) (s : NatState) (source : Source R B top root inv dst x names T s)
    (left : i+fuel=T.length) (idx : s.mem 3=i) (populated : ∀j,j < i → s.mem (dst+j)=T[j]!) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ (4*treeDepth x+8)*fuel+1 ∧ BEval R NativeRawSnapshot.loop s cost d ∧
      wordsAt d.mem dst T ∧ Frame dst T.length s d := by
  induction fuel generalizing i s with
  | zero =>
    have here : i=T.length := by omega
    have fit := source.imageHigh
    have cv := vr s 3 (by decide) idx (by omega:i<R)
    have lv := vr s 2 (by decide) source.len (by omega:T.length<R)
    have run : BEval R NativeRawSnapshot.loop s 1 s := .stop ⟨cv.2,lv.2⟩ (by rw [cv.1,lv.1,here])
    exact ⟨1,s,by simp,run,by simpa [wordsAt,here] using populated,Frame.id s⟩
  | succ f ih =>
    have live : i<T.length := by omega
    have width := source.imageHigh
    cases x with
    | none =>
      have lengths := source.spellsText.length_eq
      simp [entries] at lengths
      omega
    | some tree =>
      let a:=T[i]
      have symbol : T[i]?=some a := List.getElem?_eq_getElem live
      obtain ⟨j,u,upb,run,ans,atU,uf,heap⟩:=lookup i a s source idx symbol live
      have uSrc := carrySource source uf
      have writeAddr : val R u (reg 17+reg 3) (dst+i) := by
        refine ⟨?_,(vr u 17 (by decide) uSrc.image (by omega)).2,(vr u 3 (by decide) atU (by omega)).2⟩
        change u.mem 17+u.mem 3=dst+i
        rw [uSrc.image,atU]
      let v:=u.put (dst+i) a
      have aFit : a < R := uSrc.letters a (List.mem_of_getElem? symbol)
      have save : BEval R NativeRawSnapshot.store u 1 v := by
        have ext : Outside 64 ((reg 17+reg 3:Expr).eval u.mem) := by rw [writeAddr.1];exact Or.inr (by have := source.imageLow;omega)
        change BEval R (Cmd.store (reg 17+reg 3) (reg 46)) u 1 (u.put (dst+i) a)
        rw [←writeAddr.1,←ans]
        exact .store writeAddr.2 ext (vr u 46 (by decide) ans aFit).2
      have vf : Frame dst T.length u v := putFrame u _ _ (Or.inr ⟨by omega,by omega⟩)
      have vIdx : v.mem 3=i := by
        have dis : 3 ≠ dst+i := by have := source.imageLow;omega
        simpa [v,NatState.put,Function.update_of_ne dis] using atU
      let w:=v.put 3 (i+1)
      have move : BEval R (incr 3) v 1 w := by
        apply setVal
        refine ⟨?_,(vr v 3 (by decide) vIdx (by omega)).2,by change 1<R;omega⟩
        change v.mem 3+1=i+1
        rw [vIdx]
      have wf:=uf.join (vf.join (putFrame v 3 (i+1) (Or.inl (by decide))))
      have enough : ∀r,r < i+1 → w.mem (dst+r)=T[r]! := by
        intro r prev
        have away : dst+r≠3 := by have := source.imageLow;omega
        by_cases eq:r=i
        · subst r
          simpa [w,v,a,NatState.put,Function.update_of_ne away] using (show T[i]=T[i]! from by rw [getElem!_pos T i live])
        · have rd : dst+r≠dst+i:=by omega
          apply (show w.mem (dst+r)=u.mem (dst+r) from by simp [w,v,NatState.put,Function.update_of_ne away,Function.update_of_ne rd]).trans
          exact (heap (dst+r) (by have := source.imageLow;omega)).trans (populated r (by omega))
      obtain ⟨n,d,nb,tail,pop,df⟩:=ih (i+1) w (carrySource source wf) (by omega) (by simp [w,NatState.put]) enough
      have turn : BEval R NativeRawSnapshot.step s (j+(1+1)) w := .seq run (.seq save move)
      have cv := vr s 3 (by decide) idx (by omega:i<R)
      have lv := vr s 2 (by decide) source.len (by omega:T.length<R)
      refine ⟨1+(j+(1+1))+n,d,?_,.more ⟨cv.2,lv.2⟩ (by rw [cv.1,lv.1];exact live) turn tail,pop,wf.join df⟩
      change n ≤ (4*depth tree+8)*f+1 at nb
      change 1+(j+(1+1))+n ≤ (4*depth tree+8)*(f+1)+1
      rw [Nat.mul_succ]
      omega

theorem solution : NativeRawSnapshot.Natural := by
  constructor
  · intro R B top root inv dst x names T s source
    let u:=s.put 3 0
    have run : BEval R (.set 3 0) s 1 u := .set (by change 0<R;have := source.imageHigh;omega)
    have uf : Frame dst T.length s u := putFrame s 3 0 (Or.inl (by decide))
    obtain ⟨n,d,nb,go,out,df⟩:=scan T.length 0 u (carrySource source uf) (by omega) (by simp [u,NatState.put]) (by omega)
    have final:=uf.join df
    exact ⟨1+n,d,by unfold NativeRawSnapshot.work;omega,.seq run go,out,final.inp,final.out,final.mem,carrySource source final⟩
  · have already:=native_raw_symbol_at_ordinal.2.2
    dsimp only [NativeRawSnapshot.program,NativeRawSnapshot.loop,NativeRawSnapshot.step,prepare,NativeRawSnapshot.store,incr,Cmd.room,Expr.need]
    (repeat' first | exact already | apply And.intro) <;> decide
