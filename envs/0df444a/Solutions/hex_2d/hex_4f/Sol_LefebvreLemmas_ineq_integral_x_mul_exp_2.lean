-- Prove2me | solution 2 for LefebvreLemmas.ineq_integral_x_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:46:46.14522+00:00
-- url     : https://prove2.me/submissions/9e4f4752-8e89-4888-b52e-4cf59d37f85e

import Mathlib

set_option autoImplicit false

theorem solution : ∫ x in (0 : ℝ)..1, x * Real.exp x = 1 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => (x - 1) * Real.exp x) (x * Real.exp x) x := by
    intro x _
    have := ((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_exp x)
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
