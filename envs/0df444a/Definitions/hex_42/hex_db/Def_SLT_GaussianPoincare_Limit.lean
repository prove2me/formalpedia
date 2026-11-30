-- Prove2me | Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
-- name    : SLT_GaussianPoincare_Limit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:14:09.747504+00:00
-- url     : https://prove2.me/theorems/42dbe3a6-6a86-550f-8826-3c4b2d18da0a
-- title:
--   Limit
-- statement:
--   Definitions and structural lemmas for Limit, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Theorems.hex_b0.hex_89.Thm_EfronSteinApp_CompactlySupportedSmooth_bounded
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
namespace GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
abbrev stdGaussian : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, inferInstance⟩
def rademacherLaw (n : ℕ) [NeZero n] : ProbabilityMeasure ℝ :=
  ⟨(rademacherProductMeasure n).map (rademacherSumProd n),
   Measure.isProbabilityMeasure_map (Measurable.aemeasurable (measurable_rademacherSumProd n))⟩
abbrev stdGaussianMeasure : Measure ℝ := stdGaussian.toMeasure
instance : IsProbabilityMeasure stdGaussianMeasure := stdGaussian.prop
def compactlySupportedToBCF {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous
    (Classical.choose hf.bounded) (Classical.choose_spec hf.bounded)
@[simp]
lemma compactlySupportedToBCF_apply {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) (x : ℝ) :
    compactlySupportedToBCF hf x = f x := by
  simp only [compactlySupportedToBCF]
  rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
def compactlySupportedSqToBCF {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    BoundedContinuousFunction ℝ ℝ :=
  let C := Classical.choose hf.bounded
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (f x)^2)
    (hf.continuous.pow 2) (C^2) (fun x => by
      simp only [Real.norm_eq_abs]
      rw [abs_pow]
      have hCnonneg : 0 ≤ C := le_trans (norm_nonneg _) (Classical.choose_spec hf.bounded 0)
      have habs := Classical.choose_spec hf.bounded x
      rw [Real.norm_eq_abs] at habs
      refine sq_le_sq' ?_ habs
      calc -C ≤ 0 := neg_nonpos_of_nonneg hCnonneg
           _ ≤ |f x| := abs_nonneg _)
def derivToBCF {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    BoundedContinuousFunction ℝ ℝ :=
  let C := Classical.choose (deriv_bounded_of_compactlySupported hf)
  BoundedContinuousFunction.ofNormedAddCommGroup (deriv f)
    (deriv_continuous_of_compactlySupported hf) C
    (fun x => by
      rw [Real.norm_eq_abs]
      exact (Classical.choose_spec (deriv_bounded_of_compactlySupported hf)).2 x)
def derivAbsToBCF {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    BoundedContinuousFunction ℝ ℝ :=
  let C := Classical.choose (deriv_bounded_of_compactlySupported hf)
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => |deriv f x|)
    ((deriv_continuous_of_compactlySupported hf).abs) C
    (fun x => by
      simp only [Real.norm_eq_abs, abs_abs]
      exact (Classical.choose_spec (deriv_bounded_of_compactlySupported hf)).2 x)
def derivSqToBCF {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    BoundedContinuousFunction ℝ ℝ :=
  let C := Classical.choose (deriv_bounded_of_compactlySupported hf)
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (deriv f x)^2)
    ((deriv_continuous_of_compactlySupported hf).pow 2) (C^2)
    (fun x => by
      simp only [Real.norm_eq_abs]
      rw [abs_pow]
      have hCnonneg : 0 ≤ C := (Classical.choose_spec (deriv_bounded_of_compactlySupported hf)).1
      have habs := (Classical.choose_spec (deriv_bounded_of_compactlySupported hf)).2 x
      refine sq_le_sq' ?_ habs
      calc -C ≤ 0 := neg_nonpos_of_nonneg hCnonneg
           _ ≤ |deriv f x| := abs_nonneg _)
def rescaledDiff (n : ℕ) [NeZero n] (f : ℝ → ℝ) (x : RademacherSpace n) : ℝ :=
  Real.sqrt n / 2 * (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))
def rademacherSumShifted (n : ℕ) [NeZero n] (i : Fin n) (x : RademacherSpace n) : ℝ :=
  rademacherSumProd n x - 2 * x i / Real.sqrt n
lemma mul_log_bounded_on_Icc (C : ℝ) (_ : 0 ≤ C) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc 0 (C^2), |x * Real.log x| ≤ M := by
  -- The function x * log x is continuous on ℝ (with convention 0 * log 0 = 0)
  -- and [0, C²] is compact, so it attains a maximum
  have hcont : ContinuousOn (fun x => x * Real.log x) (Set.Icc 0 (C^2)) :=
    Real.continuous_mul_log.continuousOn
  have hcompact : IsCompact (Set.Icc 0 (C^2)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcont
  use M
  intro x hx
  exact hM x hx
lemma sq_mul_log_sq_bounded_of_compactlySupported {f : ℝ → ℝ}
    (hf : CompactlySupportedSmooth f) :
    ∃ M : ℝ, ∀ x : ℝ, |(f x)^2 * Real.log ((f x)^2)| ≤ M := by
  obtain ⟨C, hC⟩ := hf.bounded
  have hCnonneg : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  -- Get bound M on x * log x for x ∈ [0, C²]
  obtain ⟨M, hM⟩ := mul_log_bounded_on_Icc C hCnonneg
  use M
  intro x
  -- (f x)² ∈ [0, C²] since |f x| ≤ C
  have hfx_bound : (f x)^2 ∈ Set.Icc 0 (C^2) := by
    constructor
    · exact sq_nonneg _
    · have h := hC x
      rw [Real.norm_eq_abs] at h
      have habs : |f x| ≤ C := h
      calc (f x)^2 = |f x|^2 := (sq_abs (f x)).symm
        _ ≤ C^2 := by
          apply sq_le_sq'
          · calc -C ≤ 0 := neg_nonpos_of_nonneg hCnonneg
              _ ≤ |f x| := abs_nonneg _
          · exact habs
  exact hM _ hfx_bound
lemma continuous_sq_mul_log_sq {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Continuous (fun x => (f x)^2 * Real.log ((f x)^2)) :=
  (hf.continuous.pow 2).mul_log
def compactlySupportedSqMulLogToBCF {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    BoundedContinuousFunction ℝ ℝ :=
  let M := Classical.choose (sq_mul_log_sq_bounded_of_compactlySupported hf)
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (f x)^2 * Real.log ((f x)^2))
    (continuous_sq_mul_log_sq hf) M (fun x => by
      rw [Real.norm_eq_abs]; exact Classical.choose_spec (sq_mul_log_sq_bounded_of_compactlySupported hf) x)
end GaussianPoincare
end


