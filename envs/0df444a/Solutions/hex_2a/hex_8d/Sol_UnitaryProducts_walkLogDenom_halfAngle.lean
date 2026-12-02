-- Prove2me | solution 1 for UnitaryProducts.walkLogDenom_halfAngle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:39.079487+00:00
-- url     : https://prove2.me/submissions/3ce0aa97-992e-4d50-be08-b9cd5e4e01f7

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian

set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
namespace UnitaryProducts
theorem _root_.solution (w t : ℝ) :
    1 - 2 * t * (1 - t) * (1 - Real.cos (w / 2)) =
      Real.cos (w / 4) ^ 2 + Real.sin (w / 4) ^ 2 * (2 * t - 1) ^ 2 := by
  rw [show w / 2 = 2 * (w / 4) by ring, Real.cos_two_mul]
  linear_combination (-(2 * t - 1) ^ 2) * Real.sin_sq_add_cos_sq (w / 4)
end UnitaryProducts
