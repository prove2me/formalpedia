-- Prove2me | solution 1 for CoadjointFlagSync.quantitative_strict_saddle_cs_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:41:58.935776+00:00
-- url     : https://prove2.me/submissions/6ad0a1f3-fb20-4b5c-8a89-b2a4d1b57637

import Mathlib

theorem solution (D1 D2 x1 x2 : Int)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) :
    (D1 * x1 + D2 * x2) ^ 4 ≤ 2 * (D1 + D2) ^ 2 * (D1 ^ 2 * x1 ^ 4 + D2 ^ 2 * x2 ^ 4) := by
  have h1 : (D1 * x1 + D2 * x2) ^ 2 ≤ (D1 + D2) * (D1 * x1 ^ 2 + D2 * x2 ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg hD1 hD2) (sq_nonneg (x1 - x2))]
  have h2 : (D1 * x1 ^ 2 + D2 * x2 ^ 2) ^ 2 ≤ 2 * (D1 ^ 2 * x1 ^ 4 + D2 ^ 2 * x2 ^ 4) := by
    nlinarith [sq_nonneg (D1 * x1 ^ 2 - D2 * x2 ^ 2)]
  have h0 : 0 ≤ (D1 * x1 + D2 * x2) ^ 2 := sq_nonneg _
  have h3 : ((D1 * x1 + D2 * x2) ^ 2) ^ 2 ≤ ((D1 + D2) * (D1 * x1 ^ 2 + D2 * x2 ^ 2)) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  calc (D1 * x1 + D2 * x2) ^ 4 = ((D1 * x1 + D2 * x2) ^ 2) ^ 2 := by ring
    _ ≤ ((D1 + D2) * (D1 * x1 ^ 2 + D2 * x2 ^ 2)) ^ 2 := h3
    _ = (D1 + D2) ^ 2 * (D1 * x1 ^ 2 + D2 * x2 ^ 2) ^ 2 := by ring
    _ ≤ (D1 + D2) ^ 2 * (2 * (D1 ^ 2 * x1 ^ 4 + D2 ^ 2 * x2 ^ 4)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring
