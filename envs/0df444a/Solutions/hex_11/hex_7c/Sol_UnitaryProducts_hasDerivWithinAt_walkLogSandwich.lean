-- Prove2me | solution 1 for UnitaryProducts.hasDerivWithinAt_walkLogSandwich
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:40.793056+00:00
-- url     : https://prove2.me/submissions/5c6258f5-cd0d-4b10-9991-9c1d3ff3d0cd

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_17.hex_cc.Thm_UnitaryProducts_hasDerivWithinAt_walkLogResolvent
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
namespace UnitaryProducts
theorem _root_.solution {V D : ℝ → A} {Vd Dd : A} {s t : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V Vd S s)
    (hD : HasDerivWithinAt D Dd S s)
    (hu : IsUnit (1 + t • (V s - 1))) :
    HasDerivWithinAt
      (fun r ↦ walkLogResolvent (V r) t * D r * walkLogResolvent (V r) t)
      (walkLogResolvent (V s) t * Dd * walkLogResolvent (V s) t -
        t • (walkLogResolvent (V s) t * Vd * walkLogResolvent (V s) t *
          D s * walkLogResolvent (V s) t +
          walkLogResolvent (V s) t * D s * walkLogResolvent (V s) t *
          Vd * walkLogResolvent (V s) t)) S s := by
  have hZ := hasDerivWithinAt_walkLogResolvent hV hu
  refine (((hZ.mul hD).mul hZ).congr (fun r _ ↦ rfl) rfl).congr_deriv ?_
  simp only [Pi.mul_apply, add_mul, smul_mul_assoc, mul_smul_comm, neg_smul,
    neg_mul, mul_neg, smul_add, mul_assoc] ; abel
end UnitaryProducts
