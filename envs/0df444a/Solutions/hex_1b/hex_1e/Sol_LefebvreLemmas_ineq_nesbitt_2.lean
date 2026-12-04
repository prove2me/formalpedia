-- Prove2me | solution 2 for LefebvreLemmas.ineq_nesbitt
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:55.014858+00:00
-- url     : https://prove2.me/submissions/7fefaaa3-ed6a-426a-9c5c-b0d457307f6b

import Mathlib

set_option autoImplicit false

theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have h1 : 0 < b + c := by linarith
  have h2 : 0 < c + a := by linarith
  have h3 : 0 < a + b := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (by positivity) h3.ne',
    div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_nonneg h3.le (sq_nonneg (a - b)), mul_nonneg h1.le (sq_nonneg (b - c)),
    mul_nonneg h2.le (sq_nonneg (c - a))]
