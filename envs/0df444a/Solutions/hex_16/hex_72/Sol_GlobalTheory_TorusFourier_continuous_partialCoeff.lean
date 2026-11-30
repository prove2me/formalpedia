-- Prove2me | solution 1 for GlobalTheory.TorusFourier.continuous_partialCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:55:42.358714+00:00
-- url     : https://prove2.me/submissions/4856e932-94b1-4995-a4d0-3976fc92f618

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_63.hex_83.Thm_GlobalTheory_TorusFourier_norm_eNeg
import Theorems.hex_82.hex_b3.Thm_GlobalTheory_TorusFourier_continuous_eNeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [MeasurableSpace W₁] [BorelSpace W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure]
omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [μ₁.IsAddHaarMeasure]
namespace GlobalTheory.TorusFourier
theorem _root_.solution {D₁ : Set W₁} (h1 : μ₁ D₁ ≠ ⊤) (j : W₁ →ₗ[ℝ] W) {f : W → ℂ}
    (hc : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (ν : W₁ →ₗ[ℝ] ℝ) :
    Continuous (partialCoeff μ₁ D₁ j f ν) := by
  have hj := j.continuous_of_finiteDimensional
  have hν := continuous_eNeg ν
  haveI : IsFiniteMeasure (μ₁.restrict D₁) := isFiniteMeasure_restrict.2 h1
  unfold partialCoeff coeff
  simp only [setAverage_eq]
  refine Continuous.const_smul ?_ _
  refine continuous_of_dominated (bound := fun _ => C) (fun b => ?_) (fun b => ?_)
    (integrable_const C) ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact Filter.Eventually.of_forall fun s => by rw [norm_mul, norm_eNeg, mul_one]; exact hC _
  · exact Filter.Eventually.of_forall fun s => by fun_prop
end GlobalTheory.TorusFourier
