-- Prove2me | solution 1 for UnitaryProducts.walkLogResolvent_mul_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:46.526573+00:00
-- url     : https://prove2.me/submissions/dad653bd-a440-4207-ae69-fe62c25b8d7a

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
omit [CompleteSpace A]
namespace UnitaryProducts
theorem _root_.solution (V : A) (u : ℝ)
    (hu : IsUnit (1 + u • (V - 1))) :
    u • ((V - 1) * walkLogResolvent V u) = 1 - walkLogResolvent V u := by
  have hsum : walkLogResolvent V u + u • ((V - 1) * walkLogResolvent V u) = 1 := by
    rw [show walkLogResolvent V u + u • ((V - 1) * walkLogResolvent V u) =
        (1 + u • (V - 1)) * walkLogResolvent V u by
      rw [add_mul, one_mul, smul_mul_assoc]]
    exact Ring.mul_inverse_cancel _ hu
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hsum)
end UnitaryProducts
