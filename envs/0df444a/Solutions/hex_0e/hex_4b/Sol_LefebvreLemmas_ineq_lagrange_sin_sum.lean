-- Prove2me | solution 1 for LefebvreLemmas.ineq_lagrange_sin_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:46:24.280996+00:00
-- url     : https://prove2.me/submissions/55542316-a7cb-4244-8ea2-e64517288443

import Mathlib
set_option autoImplicit false
theorem solution (x : ℝ) (n : ℕ) :
    2 * Real.sin (x / 2) * ∑ k ∈ Finset.Icc 1 n, Real.sin (k * x) =
      Real.cos (x / 2) - Real.cos ((n + 1 / 2) * x) := by
  induction n with
  | zero => norm_num [div_eq_mul_inv, mul_comm]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    push_cast
    rw [Real.two_mul_sin_mul_sin]
    have h₁ : x / 2 - ((n : ℝ) + 1) * x = -((n + 1 / 2) * x) := by ring
    have h₂ : x / 2 + ((n : ℝ) + 1) * x = (n + 1 + 1 / 2) * x := by ring
    rw [h₁, h₂, Real.cos_neg]
    ring
