-- Prove2me | solution 1 for UnitaryProducts.hasDerivWithinAt_ringInverse_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:03.565198+00:00
-- url     : https://prove2.me/submissions/5e88f8fe-8431-459c-835f-445a87404271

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
namespace UnitaryProducts
theorem _root_.solution {V : ℝ → A} {D : A} {s : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V D S s) (hu : IsUnit (V s)) :
    HasDerivWithinAt (fun r ↦ Ring.inverse (V r))
      (-(Ring.inverse (V s) * D * Ring.inverse (V s))) S s := by
  obtain ⟨u, hu⟩ := hu
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  rw [hu] at hi
  refine ((hi.comp_hasDerivWithinAt s hV).congr (fun r _ ↦ rfl) rfl).congr_deriv ?_
  simp only [ContinuousLinearMap.neg_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ← hu, Ring.inverse_unit]
end UnitaryProducts
