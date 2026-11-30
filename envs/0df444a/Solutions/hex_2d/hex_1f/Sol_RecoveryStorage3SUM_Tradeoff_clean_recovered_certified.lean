-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.clean_recovered_certified
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:04:58.062346+00:00
-- url     : https://prove2.me/submissions/3da82120-be48-47b0-8c51-456111e9b4e4

import Mathlib
set_option autoImplicit false
theorem solution (cls : Finset (ℤ × ℤ)) (marked : Finset ℤ) (c : ℤ)
    (hclean : ∀ x ∈ cls, x.1 + x.2 ∈ marked → x.1 + x.2 = c) :
    (∑ x ∈ cls.filter (fun x => x.1 + x.2 ∉ marked), (x.1 + x.2 - c) ^ 2) =
      ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hm : x.1 + x.2 ∈ marked
  · rw [if_neg (not_not.mpr hm), hclean x hx hm]; ring
  · rw [if_pos hm]
