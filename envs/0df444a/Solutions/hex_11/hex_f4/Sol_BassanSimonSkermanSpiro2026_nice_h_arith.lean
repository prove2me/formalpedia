-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.nice_h_arith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:32:28.654373+00:00
-- url     : https://prove2.me/submissions/32e150ff-4337-4559-9eee-05a2af0d9ad6

import Mathlib
theorem solution (α β p : ℝ) (hα : 0 < α) (hα6 : α ≤ 1 / 6) (hβ1 : α / 2 ≤ β) (hβ2 : β ≤ α)
    (hp1 : 1 / 3 + β ≤ p) (hp2 : p ≤ 2 / 3 - β) :
    2 / 9 + α / 8 ≤ p * (1 - p) ∧ 1 - 2 * (2 / 9 + 19 * α / 200) ≤ 5 / 9 - α / 10 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hp2)]
  · linarith
