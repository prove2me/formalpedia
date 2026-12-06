-- Prove2me | Definitions.hex_ad.hex_87.Def_SscSubsetTape
-- name    : SscSubsetTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:02.160922+00:00
-- url     : https://prove2.me/theorems/ad8708c9-b87e-5009-b4e4-d7452acc5b39
-- title:
--   Packed subset assignments
-- statement:
--   Expand a short assignment on a set of positions to a full-universe mask and sum over every subset exactly once.

import Definitions.hex_87.hex_09.Def_SscSetMask
import Definitions.hex_ac.hex_d6.Def_SscFilteredPorts
import Definitions.hex_26.hex_83.Def_SscGraphRows

namespace Ssc.SubsetTape

open D1 WordCode WordFunction SetMask

def scatter (n : ℕ) (x a : List Bool) := make n (fun u=>atBit x u && atBit a (tally u (atBit x)))

noncomputable def scatterRoutine {b : ℕ} {n : Store b→ℕ} {x a : Store b→List Bool}
    (N : Number n) (X : Routine x) (A : Routine a) : Routine (fun s=>scatter (n s) (x s) (a s)) := by
  let u := headIndex b
  let rank := ones (lift X) u
  apply (tab (conj (get (lift X) u) (get (lift A) rank)) N).convert
  intro s; simp only [scatter,Fin.tail_cons,Fin.cons_zero,lengthNat]

def picked {n : ℕ} (X : Finset (Fin n)) (a : Fin X.card→Bool) :=
  X.filter (fun i=>if h : i∈X then a ((X.orderIsoOfFin rfl).symm ⟨i,h⟩) else false)

theorem part {n} (X : Finset (Fin n)) (a : Fin X.card→Bool) : picked X a⊆X := Finset.filter_subset ..

theorem inside {n} (X : Finset (Fin n)) (a : Fin X.card→Bool) (u : Fin n) (hu : u∈X) :
    u∈picked X a ↔ a ((X.orderIsoOfFin rfl).symm ⟨u,hu⟩)=true := by simp [picked,hu]

theorem onRank {n} (X : Finset (Fin n)) (a : Fin X.card→Bool) (i : Fin X.card) :
    ((X.orderIsoOfFin rfl) i).val∈picked X a ↔ a i=true := by
  let e := X.orderIsoOfFin rfl
  have h := inside X a (e i).val (e i).property
  exact h.trans (by change (a (e.symm (e i))=true) ↔ _; rw [e.symm_apply_apply])

noncomputable def equivalence {n} (X : Finset (Fin n)) : (Fin X.card→Bool) ≃ ↥X.powerset where
  toFun a := ⟨picked X a,Finset.mem_powerset.mpr (part ..)⟩
  invFun S i := decide (((X.orderIsoOfFin rfl) i).val∈S.val)
  left_inv a := by
    funext i; simp only [onRank]; cases a i <;> rfl
  right_inv D := by
    apply Subtype.ext
    ext i
    by_cases h : i∈X
    · rw [inside _ _ _ h]
      simp
    · exact iff_of_false (fun m=>h (part _ _ m)) (fun m=>h (Finset.mem_powerset.mp D.property m))

theorem encoded {n} (X : Finset (Fin n)) (a : Fin X.card→Bool) :
    scatter n (write X) (List.ofFn a)=write (picked X a) := by
  apply same
  intro i
  rw [written]
  by_cases h : i∈X
  · simp only [h,decide_true,Bool.true_and]
    have pos := FilteredPorts.prior X (atBit (write X)) (fun j=>by simp [written]) i h
    let j := (X.orderIsoOfFin rfl).symm ⟨i,h⟩
    change j.val=tally i.val (atBit (write X)) at pos
    rw [←pos,atList _ j.val (by simpa using j.isLt),List.getElem_ofFn]
    change a j=decide (i∈picked X a)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,inside X a i h]
    rfl
  · have no : i∉picked X a := fun mem=>h (part _ _ mem)
    simp [h,no]

theorem enumerate {n} {R : Type} [AddCommMonoid R] (X : Finset (Fin n)) (f : Finset (Fin n)→R) :
    (Finset.range (2^X.card)).sum (fun j=>f (picked X (LeafSumMachine.assignment X.card j)))=X.powerset.sum f := by
  rw [←Fin.sum_univ_eq_sum_range]
  let E := (GraphRows.rankEquiv X.card).trans (equivalence X)
  change (∑ j : Fin (2^X.card),f (E j).val)=_
  rw [E.sum_comp (fun D=>f D.val)]
  exact Finset.sum_attach X.powerset f

end Ssc.SubsetTape


