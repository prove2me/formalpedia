-- Prove2me | solution 1 for ShiftedSemigroupCore.pigeonhole_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:16:50.097581+00:00
-- url     : https://prove2.me/submissions/d7b47b46-7035-49f8-9e0e-b6bb988f4876

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution : ∀ (m : Nat) (f : Nat → Nat),
    (∀ i, i ≤ m → f i < m) → ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  intro m f hf
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (m+1)) (t := Finset.range m) (f := f) (by simp)
    (by intro i hi; simp at hi ⊢; exact hf i (by omega))
  simp at hi hj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, by omega, heq⟩
  · exact ⟨j, i, h, by omega, heq.symm⟩
