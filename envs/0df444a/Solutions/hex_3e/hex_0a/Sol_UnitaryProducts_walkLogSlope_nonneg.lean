-- Prove2me | solution 1 for UnitaryProducts.walkLogSlope_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:14.215606+00:00
-- url     : https://prove2.me/submissions/8a18a025-b186-4b7a-b654-dfdc45efcbf2

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_c1.hex_8e.Thm_UnitaryProducts_walkLogSlope_zero
public import Theorems.hex_97.hex_72.Thm_UnitaryProducts_walkLogSlope_eq_sinBound
public import Theorems.hex_2b.hex_b5.Thm_UnitaryProducts_sinBound_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
namespace UnitaryProducts
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    0 ≤ walkLogSlope w := by
  rcases eq_or_lt_of_le hw0 with he | hp
  · rw [← he, walkLogSlope_zero]; exact zero_le_one
  · rw [walkLogSlope_eq_sinBound hp hw]; exact sinBound_nonneg hp hw
end UnitaryProducts
