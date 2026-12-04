-- Prove2me | solution 1 for LefebvreLemmas.ineq_integral_x_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:45:09.339483+00:00
-- url     : https://prove2.me/submissions/ae64823f-d92f-46ab-9905-affaed81a648

import Mathlib
set_option autoImplicit false
theorem solution : ∫ x in (0 : ℝ)..1, x * Real.exp x = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ => (x - 1) * Real.exp x) (f' := fun x : ℝ => x * Real.exp x) (by
    intro x hx
    convert! ((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x) using 1 <;> dsimp <;> ring) (by
    exact (by fun_prop : Continuous (fun x : ℝ => x * Real.exp x)).intervalIntegrable _ _)
  rw [h]
  norm_num <;> ring
