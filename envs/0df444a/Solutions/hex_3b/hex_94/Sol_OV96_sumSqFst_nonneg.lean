-- Prove2me | solution 1 for OV96.sumSqFst_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:15:14.677177+00:00
-- url     : https://prove2.me/submissions/12249cfd-8895-4616-ac95-200bf95d3c28

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (xs : List (Int × Int)) : 0 ≤ sumSqFst xs := by
  have sq : ∀ a : Int, 0 ≤ a * a := fun a => by
    rcases Int.le_total 0 a with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
      grind
  induction xs with
  | nil => simp [sumSqFst]
  | cons h tl ih => obtain ⟨u, v⟩ := h; simp only [sumSqFst]; have := sq u; omega
