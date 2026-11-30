-- Prove2me | solution 1 for Kyprianou.Ch05.positiveBarrierLaplaceDilationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:40:55.616625+00:00
-- url     : https://prove2.me/submissions/908184e6-d5c2-401f-a0a1-85074416ca94

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Dilation of the barrier Laplace integral. -/
theorem solution (F : Real → Real) (q t : Real) (ht : 0 < t) :
    (∫ x in Ioi (0 : Real), Real.exp (-q*x) * F (t*x)) =
      t⁻¹ * ∫ z in Ioi (0 : Real), Real.exp (-(q/t)*z) * F z := by
  let g : Real → Real := fun z => Real.exp (-(q/t)*z) * F z
  have he (x : Real) : Real.exp (-q*x) * F (t*x) = g (t*x) := by
    dsimp [g]
    rw [show -(q/t)*(t*x) = -q*x by field_simp [ht.ne']]
  simp_rw [he]
  rw [integral_comp_mul_left_Ioi g 0 ht, mul_zero, smul_eq_mul]
