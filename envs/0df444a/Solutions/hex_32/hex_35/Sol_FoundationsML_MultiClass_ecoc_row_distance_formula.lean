-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_row_distance_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:42:25.381047+00:00
-- url     : https://prove2.me/submissions/759163dc-dbe7-4456-b55c-940824729819

import Mathlib

theorem solution (ℓ : ℕ) (u v : Fin ℓ → ℝ)
    (hu : ∀ s, u s = -1 ∨ u s = 0 ∨ u s = 1) (hv : ∀ s, v s = -1 ∨ v s = 0 ∨ v s = 1) :
    (∑ s, (if u s = 0 ∨ v s = 0 then (1 / 2 : ℝ) else if u s = v s then 0 else 1)) =
        ∑ s, (1 - u s * v s) / 2 ∧
      ∑ s, (1 - u s * v s) / 2 = (ℓ - ∑ s, u s * v s) / 2 := by
  constructor
  · apply Finset.sum_congr rfl
    intro s _
    rcases hu s with h1 | h1 | h1 <;> rcases hv s with h2 | h2 | h2 <;> rw [h1, h2] <;> norm_num
  · rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp
