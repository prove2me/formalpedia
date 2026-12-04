-- Prove2me | solution 1 for LefebvreLemmas.ineq_cyclic_le_sum_cubes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:39:32.969964+00:00
-- url     : https://prove2.me/submissions/d3e26ad1-6744-4e45-9842-7f99b4814e5b

import Mathlib
set_option autoImplicit false
theorem solution (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  linarith only [mul_nonneg (show 0 ≤ 2*a+b by positivity) (sq_nonneg (a-b)), mul_nonneg (show 0 ≤ 2*b+c by positivity) (sq_nonneg (b-c)), mul_nonneg (show 0 ≤ 2*c+a by positivity) (sq_nonneg (c-a))]
