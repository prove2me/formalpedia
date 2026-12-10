-- Prove2me | solution 1 for DynApproxIdx.Main.native_read_catalog_slice_head
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:43:05.643873+00:00
-- url     : https://prove2.me/submissions/8ca801ae-0550-4788-8e88-820029653597

import Definitions.hex_8a.hex_d5.Def_DynApproxIdx_Main_NativeCatalogSliceHead
import Theorems.hex_de.hex_30.Thm_DynApproxIdx_Main_native_raw_symbol_at_ordinal

open DynApproxIdx.Main DynApproxIdx.Main.NativeCatalogSliceHead DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeAnchorKeyCompare (Source endpoint oriented)
open DynApproxIdx.Main.NativeCatalogSlice (Slice words atWord atSlice)
open DynApproxIdx.Main.NativeLetterIngress (inverseAt rawOrdinal)
open DynApproxIdx.Main.SignatureArena (Bin placed)
open DynApproxIdx.Main.NumericParsePass (spells)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem index {back : Bool} (x : Slice) (pos : 0 < x.size)
    (ends : endpoint back x.doc.word.length x.start x.size) :
    let i:=if back then x.start-1 else x.start
    i < x.doc.word.length ∧ x.start ≤ x.doc.word.length ∧
      (NativeCatalogSlice.view back x).head?=x.doc.word[i]? := by
  cases back
  · have e : x.start+x.size ≤ x.doc.word.length := ends
    refine ⟨by simp;omega,by omega,?_⟩
    change ((x.doc.word.drop x.start).take x.size).head?=x.doc.word[x.start]?
    rw [List.head?_eq_getElem?,List.getElem?_take_of_lt pos,List.getElem?_drop,Nat.add_zero]
  · have e : x.size ≤ x.start ∧ x.start ≤ x.doc.word.length := ends
    have lengthEq : (x.doc.word.take x.start).length=x.start := by simp [Nat.min_eq_left e.2]
    refine ⟨by simp;omega,e.2,?_⟩
    change (((x.doc.word.take x.start).reverse).take x.size).head?=x.doc.word[x.start-1]?
    rw [List.head?_eq_getElem?,List.getElem?_take_of_lt pos,List.getElem?_reverse (by omega),lengthEq]
    simp only [Nat.sub_zero]
    rw [List.getElem?_take_of_lt (by omega)]

private theorem readField {R src k : ℕ} (s : NatState) (kb : k < 6) (lo : 128 ≤ src) (hi : src+6 < R)
    (regIn : s.mem 26=src) (x : ℕ) (value : s.mem (src+k)=x) (fit : x < R) :
    val R s (atWord 26 k) x := by
  have addr : (reg 26+Expr.lit k).eval s.mem=src+k := by
    change s.mem 26+k=_
    rw [regIn]
  refine ⟨(congrArg s.mem addr).trans value,⟨(regVal s 26 src (by decide) regIn (by omega)).2,?_⟩,?_,?_⟩
  · change k < R
    omega
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,value]
    exact fit

private theorem prepare {R src : ℕ} (back : Bool) (x : Slice) (s : NatState)
    (lo : 128 ≤ src) (hi : src+6 < R) (regIn : s.mem 26=src) (rx : atSlice s.mem src x)
    (rootFit : x.doc.root < R) (invFit : x.doc.inverseBase < R) (startFit : x.start < R) :
    ∃ d,BEval R (setup back) s 3 d ∧ d.mem 38=x.doc.root ∧ d.mem 39=(if back then x.start-1 else x.start) ∧
      d.mem 48=x.doc.inverseBase ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠38 → j≠39 → j≠48 → d.mem j=s.mem j := by
  let i:=if back then x.start-1 else x.start
  let a:=s.put 38 x.doc.root
  let b:=a.put 39 i
  let d:=b.put 48 x.doc.inverseBase
  have first : BEval R (.set 38 (atWord 26 2)) s 1 a :=
    putValue (readField s (k:=2) (by decide) lo hi regIn _ (rx 2 (by decide)) rootFit)
  have read : val R a (atWord 26 4) x.start := by
    apply readField a (by decide) lo hi regIn _ _ startFit
    simpa [a,words,NatState.put,Function.update_of_ne (by omega : src+4≠38)] using rx 4 (by decide)
  have whereArg : val R a (position back) i := by
    cases back
    · exact read
    · refine ⟨?_,read.2,by change 1 < R;omega⟩
      change (atWord 26 4).eval a.mem-1=x.start-1
      rw [read.1]
  have second : BEval R (.set 39 (position back)) a 1 b := putValue whereArg
  have invVal : val R b (atWord 26 3) x.doc.inverseBase := by
    apply readField b (by decide) lo hi regIn _ _ invFit
    simpa [b,a,words,NatState.put,Function.update_of_ne (by omega : src+3≠38),
      Function.update_of_ne (by omega : src+3≠39)] using rx 3 (by decide)
  have third : BEval R (.set 48 (atWord 26 3)) b 1 d := putValue invVal
  refine ⟨d,.seq first (.seq second (.seq third (.skip _))),by simp [d,b,a,NatState.put],by simp [d,b,i,NatState.put],
    by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j u v w
  simp [d,b,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v,Function.update_of_ne w]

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
    · exact ⟨la ▸ ia _ x,lb ▸ ib _ y⟩

theorem solution : NativeCatalogSliceHead.Spec := by
  constructor
  · intro back R q src x s ready
    let i:=if back then x.start-1 else x.start
    obtain ⟨bound,startEq,head⟩:=index x ready.positive ready.ends
    change i < x.doc.word.length at bound
    let a:=x.doc.word[i]
    have exact : x.doc.word[i]?=some a := List.getElem?_eq_getElem bound
    have nonempty : x.doc.word≠[] := by intro nil;rw [nil,List.length_nil] at bound;omega
    obtain ⟨rootFit,invLo,invHi,topBound,len,letters,inv,t⟩:=ready.document
    obtain ⟨tree,depth,spell,present⟩:=t nonempty
    have sky:=ready.ceiling
    obtain ⟨u,prep,u38,u39,u48,ui,uo,preserve⟩:=prepare back x s ready.srcLo ready.srcHi ready.register ready.descriptor
      rootFit (by omega) (by omega)
    have memEq : ∀j,128 ≤ j → u.mem j=s.mem j := fun j h=>preserve j (by omega) (by omega) (by omega)
    have image : inverseAt x.doc.inverseBase u.mem x.doc.names := by
      intro id letter occ
      exact (memEq _ (by omega)).trans (inv id letter occ)
    have shell : placed x.doc.radix R x.doc.top u.mem x.doc.root tree := by
      exact carryPlaced tree x.doc.root present (fun j hj _=>memEq j hj)
    obtain ⟨cost,d,cb,run,di,doo,_,_,found,frame⟩:=native_raw_symbol_at_ordinal.2.1
      R x.doc.radix x.doc.top x.doc.root i x.doc.inverseBase a tree u x.doc.names x.doc.word
      (by omega) spell len exact (letters a (List.mem_of_getElem? exact)) u38 u39 u48 invLo (by omega) image shell
    refine ⟨3+cost,a,d,by omega,.seq prep run,head.trans exact,found,di.trans ui,doo.trans uo,?_⟩
    intro j h
    have neq (r : ℕ) (hr : r∈scratch) : j≠r := fun eq=>h (eq ▸ hr)
    exact (frame j (neq 38 (by decide)) (neq 39 (by decide)) (neq 46 (by decide)) (neq 56 (by decide))).trans
      (preserve j (neq 38 (by decide)) (neq 39 (by decide)) (neq 48 (by decide)))
  · intro back
    have setupRoom : (setup back).room := by
      cases back <;> dsimp [setup,position,atWord,cmds,Cmd.room,Expr.need] <;> decide
    exact ⟨setupRoom,native_raw_symbol_at_ordinal.2.2⟩
