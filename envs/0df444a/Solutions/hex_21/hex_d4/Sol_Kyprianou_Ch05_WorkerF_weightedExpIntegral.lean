-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.weightedExpIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:06.339369+00:00
-- url     : https://prove2.me/submissions/d1a64a12-dd50-4186-96ed-24b967fa7ac8

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false


/-- Combine exponentials and integrate the exponential kernel on the positive halfline. -/
theorem solution (alpha beta : ℝ)
    (ha : 0 ≤ alpha) (hb : 0 < beta) :
    (∫ y in Ioi (0 : ℝ), beta * Real.exp (-beta*y) * Real.exp (-alpha*y)) =
      beta / (alpha+beta) := by
  have hab : 0 < alpha + beta := by linarith
  have hf : (fun y : ℝ => beta * Real.exp (-beta*y) * Real.exp (-alpha*y)) =
      fun y => beta * Real.exp (-(alpha+beta)*y) := by
    funext y
    rw [mul_assoc, ← Real.exp_add]
    congr 2 <;> ring
  rw [hf, integral_const_mul, integral_exp_mul_Ioi (by linarith : -(alpha+beta) < 0) 0]
  have hn : -(alpha+beta) ≠ 0 := neg_ne_zero.mpr (ne_of_gt hab)
  simp only [mul_zero, Real.exp_zero]
  field_simp [hn, ne_of_gt hab] <;> ring

