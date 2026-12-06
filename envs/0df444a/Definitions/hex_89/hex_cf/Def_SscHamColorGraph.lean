-- Prove2me | Definitions.hex_89.hex_cf.Def_SscHamColorGraph
-- name    : SscHamColorGraph
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:37:10.16616+00:00
-- url     : https://prove2.me/theorems/89cf6514-7301-5d5c-81e6-005bfe9c94e1
-- title:
--   Compressed connectivity on boundary components
-- statement:
--   A polynomial word routine decides whether candidate edges connect the colored boundary terminals.

import Definitions.hex_6a.hex_8e.Def_SscHamColorWords

namespace Ssc.HamColorGraph

open D1 WordCode WordFunction SetMask TapeTask CoverMasks CoverQueryTask HamMasks

def listIds (ctx s : List Bool) := WordSelection.table (nSize ctx) (atBit (HamMasks.terminals ctx s))
def sizeOf (ctx s : List Bool) := tally (nSize ctx) (atBit (HamMasks.terminals ctx s))
def edge (ctx sub : List Bool) (u v : ℕ) := decide (0<tally (mSize ctx) (fun i=>atBit sub i &&
  (atBit (row (mat ctx false) i) u && atBit (row (mat ctx true) i) v)))
def linked (ctx sub cols ids : List Bool) (t x y : ℕ) :=
  edge ctx sub (entry ids x).length (entry ids y).length || decide (CoverGuess.value (t-1) cols x=CoverGuess.value (t-1) cols y)
def table (ctx sub cols ids : List Bool) (t : ℕ) := arrayWords t (fun x=>make t (fun y=>linked ctx sub cols ids t x y))
def good (ctx s sub cols : List Bool) :=
  let t := sizeOf ctx s
  HamWordFlood.connected (threeWords (natWord t) (table ctx sub cols (listIds ctx s) t) (natWord 0))

variable {b : ℕ} {c a e w ids : Store b→List Bool} {u v t : Store b→ℕ}
noncomputable def idsCode (C : Routine c) (A : Routine a) : Routine (fun x=>listIds (c x) (a x)) := by
  apply (WordSelection.collect (get (lift (termCode C A)) (headIndex b)) (nCode C)).convert
  intro x; simp only [listIds,Fin.tail_cons,Fin.cons_zero,lengthNat]
noncomputable def countCode (C : Routine c) (A : Routine a) : Number (fun x=>sizeOf (c x) (a x)) := ones (termCode C A) (nCode C)

noncomputable def edgeCode (C : Routine c) (E : Routine e) (U : Number u) (V : Number v) : Truth (fun x=>edge (c x) (e x) (u x) (v x)) := by
  let i := headIndex b
  let left := get (indexWord (lift (matCode C false)) i) (lift U)
  let right := get (indexWord (lift (matCode C true)) i) (lift V)
  apply (any (conj (get (lift E) i) (conj left right)) (mCode C)).convert
  intro s; simp only [edge,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def linkCode (C : Routine c) (E : Routine e) (W : Routine w) (I : Routine ids) (T : Number t) (U : Number u) (V : Number v) :
    Truth (fun s=>linked (c s) (e s) (w s) (ids s) (t s) (u s) (v s)) :=
  disj (edgeCode C E (size (selectWord I U)) (size (selectWord I V))) (eqTest (HamColorWords.labelCode T W U) (HamColorWords.labelCode T W V))
noncomputable def tableCode (C : Routine c) (E : Routine e) (W : Routine w) (I : Routine ids) (T : Number t) :
    Routine (fun s=>table (c s) (e s) (w s) (ids s) (t s)) := by
  let p := lift (headIndex b)
  let q := headIndex (b+1)
  let h := linkCode (lift (lift C)) (lift (lift E)) (lift (lift W)) (lift (lift I)) (lift (lift T)) p q
  apply (writeArray (tab h (lift T)) T).convert
  intro s; simp only [table,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def check (C : Routine c) (A : Routine a) (E : Routine e) (W : Routine w) : Truth (fun s=>good (c s) (a s) (e s) (w s)) :=
  let t := countCode C A
  compose HamWordFlood.test (Fin.cases t (Fin.cases (tableCode C E W (idsCode C A) t) (Fin.cases (constant 0) (fun j=>Fin.elim0 j))))

variable {m n : ℕ} (src dst : Fin m→Fin n) (G S T : Finset (Fin m))
theorem edgeOK (u v : Fin n) : edge (HamMasks.context src dst G) (write T) u.val v.val=decide (∃i∈T,src i=u ∧ dst i=v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge,HamMasks.context,mSize,mat,atZero,atOne,atTwo,lengthNat,Bool.false_eq_true,if_false,if_true,
    decide_eq_true_eq,tallyPos,Bool.and_eq_true,rowEq,written,Finset.mem_singleton]
  exact exists_congr (fun i=>by tauto)

def color {n : ℕ} (U : Finset (Fin n)) (w : List Bool) : U→U :=
  let v := (U.orderIsoOfFin rfl).toEquiv
  fun x=>v (HamColorWords.label U.card w (v.symm x))

theorem value (cols : List Bool) (ht : 0<(HamCuts.terminals src dst S).card) :
    let U := HamCuts.terminals src dst S
    let a : U := U.orderIsoOfFin rfl ⟨0,ht⟩
    good (HamMasks.context src dst G) (write S) (write T) cols=
      HamCuts.connectTest (fun x y : U=>decide ((∃i∈T,src i=x.val ∧ dst i=y.val) ∨ color U cols x=color U cols y)) a := by
  intro U a
  let ctx := HamMasks.context src dst G
  let v := (U.orderIsoOfFin rfl).toEquiv
  let graph := fun x y : U=>decide ((∃i∈T,src i=x.val ∧ dst i=y.val) ∨ color U cols x=color U cols y)
  have term : HamMasks.terminals ctx (write S)=write U := exactTerms src dst G S
  have nctx : nSize ctx=n := by simp [ctx,nSize,HamMasks.context]
  have t : sizeOf ctx (write S)=U.card := by rw [sizeOf,term,nctx,CoverTests.cardEq]
  let ids := listIds ctx (write S)
  have idEq (j : Fin U.card) : (entry ids j.val).length=(v j).val.val := by
    change (entry (WordSelection.table (nSize ctx) (atBit (HamMasks.terminals ctx (write S)))) j.val).length=_
    rw [term,nctx,CoverRestrict.encodeIds,show entry (packed (fun j : Fin U.card=>natWord ((U.orderEmbOfFin rfl j).val))) j.val=
      natWord ((U.orderEmbOfFin rfl j).val) from PackingScore.atIndex _ j,lengthNat]
    rfl
  let data := table ctx (write T) cols ids U.card
  have mat_ (i j : Fin U.card) : atBit (row data i.val) j.val=graph (v i) (v j) := by
    change atBit (entry (arrayWords U.card (fun x=>make U.card (linked ctx (write T) cols ids U.card x))) i.val) j.val=_
    rw [CoverGuess.readArray _ _ _ i.isLt,created,linked,idEq,idEq,edgeOK]
    apply Bool.eq_iff_iff.mpr
    simp only [graph,Bool.or_eq_true,decide_eq_true_eq]
    apply or_congr_right
    simp only [color,show (U.orderIsoOfFin rfl).toEquiv=v from rfl,Equiv.symm_apply_apply,EmbeddingLike.apply_eq_iff_eq]
    exact (Fin.val_inj (a:=HamColorWords.label U.card cols i) (b:=HamColorWords.label U.card cols j))
  change HamWordFlood.connected (threeWords (natWord (sizeOf ctx (write S))) (table ctx (write T) cols ids (sizeOf ctx (write S))) (natWord 0))=_
  rw [t]
  have check_ := HamWordFlood.correct (fun x y=>graph (v x) (v y)) data mat_ (⟨0,ht⟩ : Fin U.card)
  exact check_.trans (HamWordFlood.relabel v graph ⟨0,ht⟩)

end Ssc.HamColorGraph


