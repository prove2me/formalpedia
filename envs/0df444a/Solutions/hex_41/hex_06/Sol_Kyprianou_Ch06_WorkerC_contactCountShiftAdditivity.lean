-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.contactCountShiftAdditivity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:07:22.34912+00:00
-- url     : https://prove2.me/submissions/de5748b7-0dc0-4d99-813e-5805df0c6af0

import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (a b : NNReal) :
    (C ∩ Ioc 0 (a+b)).ncard =
      (C ∩ Ioc 0 a).ncard +
        ({r : NNReal | 0 < r ∧ r ≤ b ∧ a+r ∈ C}).ncard := by
  let A := C ∩ Ioc 0 a
  let B := C ∩ Ioc a (a+b)
  let D : Set NNReal := {r | 0 < r ∧ r ≤ b ∧ a+r ∈ C}
  have he : C ∩ Ioc 0 (a+b) = A ∪ B := by
    ext r
    change (r ∈ C ∧ 0 < r ∧ r ≤ a+b) ↔
      (r ∈ C ∧ 0 < r ∧ r ≤ a) ∨ (r ∈ C ∧ a < r ∧ r ≤ a+b)
    constructor
    · intro h
      by_cases hr : r ≤ a
      · exact Or.inl ⟨h.1,h.2.1,hr⟩
      · exact Or.inr ⟨h.1,lt_of_not_ge hr,h.2.2⟩
    · rintro (h | h)
      · exact ⟨h.1,h.2.1,h.2.2.trans (le_add_of_nonneg_right zero_le)⟩
      · exact ⟨h.1,zero_le.trans_lt h.2.1,h.2.2⟩
  have hd : Disjoint A B := Set.disjoint_left.mpr fun r ha hb =>
    (not_lt_of_ge ha.2.2) hb.2.1
  have hfB : B.Finite := (hfin (a+b)).subset
    (fun r hr => ⟨hr.1,zero_le.trans_lt hr.2.1,hr.2.2⟩)
  have hBD : (fun r : NNReal => a+r) '' D = B := by
    ext r
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv.2.2,by simpa using add_lt_add_left hv.1 a,
        add_le_add_right hv.2.1 a⟩
    · intro hr
      have h : a ≤ r := hr.2.1.le
      refine ⟨r-a,⟨tsub_pos_iff_lt.mpr hr.2.1,?_,?_⟩,?_⟩
      · exact (tsub_le_iff_right).mpr (by simpa [add_comm] using hr.2.2)
      · simpa [add_tsub_cancel_of_le h] using hr.1
      · exact add_tsub_cancel_of_le h
  have hcard : B.ncard = D.ncard := by
    rw [← hBD]
    exact Set.ncard_image_of_injective D (fun _ _ h => add_left_cancel h)
  rw [he,Set.ncard_union_eq hd (hfin a) hfB,hcard]
