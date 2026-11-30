-- Prove2me | solution 1 for BernoulliLSI.entropy_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:14.972606+00:00
-- url     : https://prove2.me/submissions/bb535812-6006-4e70-8c86-cf0a56cfa593

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero


attribute [local simp] BernoulliLSI.jensenGap_self

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
open EfronSteinApp GaussianPoincare
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} [NeZero n] {f : ℝ → ℝ} (hf : Continuous f) :
    LogSobolev.entropy (rademacherLaw n).toMeasure (fun x => (f x)^2) =
    LogSobolev.entropy (rademacherProductMeasure n) (fun x => (f (rademacherSumProd n x))^2) := by
  -- The law of S_n is the pushforward of the product measure
  -- Entropy(μ.map g)(φ) = Entropy(μ)(φ ∘ g) by the pushforward property
  unfold rademacherLaw LogSobolev.entropy
  simp only [ProbabilityMeasure.coe_mk]
  have hmeas : Measurable (rademacherSumProd n) := measurable_rademacherSumProd n
  have haem : AEMeasurable (rademacherSumProd n) (rademacherProductMeasure n) := hmeas.aemeasurable
  -- For the integrands, we need AEStronglyMeasurable
  have hfsq : Continuous (fun x => (f x)^2) := hf.pow 2
  have hlog : Continuous (fun x => (f x)^2 * Real.log ((f x)^2)) :=
    hfsq.mul_log
  -- Both integrals are over finite measures, so use integral_map
  congr 1
  · -- The f*log(f) integral
    rw [integral_map haem hlog.aestronglyMeasurable]
  · -- The mean integral
    congr 1
    · rw [integral_map haem hfsq.aestronglyMeasurable]
    · rw [integral_map haem hfsq.aestronglyMeasurable]
end BernoulliLSI
