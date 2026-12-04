-- Prove2me | solution 2 for LefebvreLemmas.ineq_sum_k_div_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:49:37.324468+00:00
-- url     : https://prove2.me/submissions/6042086d-45c9-4774-acf8-8f2eaf689c71

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) / 2 ^ k = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring
