-- Prove2me | solution 1 for LefebvreLemmas.ineq_sum_k_div_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:38:24.448144+00:00
-- url     : https://prove2.me/submissions/2b44a0ac-56fb-43cf-9e99-c1a89ac1974e

import Mathlib
set_option autoImplicit false
theorem solution (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) / 2 ^ k = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  induction n with
  | zero => norm_num [Finset.sum_range_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    <;> ring
