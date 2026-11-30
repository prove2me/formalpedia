-- Prove2me | solution 1 for NullConeRegularCapMass.corner_threshold_gap
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T17:58:52.433017+00:00
-- url     : https://prove2.me/submissions/c27a7ff9-74eb-4e8e-add6-4c09e1afd301

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory

noncomputable section

namespace LocalProof

theorem mean_square_defect {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Integrable f μ) (hsq : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ^ 2 ∂μ) - 1 =
      2 * ((∫ x, f x ∂μ) - 1) + ∫ x, (f x - 1) ^ 2 ∂μ := by
  have expansion : (fun x => (f x - 1) ^ 2) = (fun x => f x ^ 2 - 2 * f x + 1) := by
    funext x
    ring
  have scaled : Integrable (fun x => 2 * f x) μ := hf.const_mul _
  have hdiff : Integrable (fun x => f x ^ 2 - 2 * f x) μ := hsq.sub scaled
  have hone : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const 1
  rw [expansion, integral_add hdiff hone, integral_sub hsq scaled, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem corner_threshold_gap {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Integrable f μ) (hsq : Integrable (fun x => f x ^ 2) μ)
    {a meanWeight hawkingCorner fillCorner : ℝ} (ha : a ≠ 0) (hweight : meanWeight ≠ 0)
    (hroot : (∫ x, f x ∂μ) = 1)
    (hH : (∫ x, f x ^ 2 ∂μ) = 1 + (hawkingCorner - fillCorner) * meanWeight / a) :
    hawkingCorner - fillCorner = a / meanWeight * (∫ x, (f x - 1) ^ 2 ∂μ) := by
  have hg := mean_square_defect μ f hf hsq
  rw [hroot, hH] at hg
  have heq : (hawkingCorner - fillCorner) * meanWeight / a =
      ∫ x, (f x - 1) ^ 2 ∂μ := by linarith only [hg]
  rw [← heq]
  field_simp [ha, hweight]

end LocalProof

theorem solution {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Integrable f μ) (hsq : Integrable (fun x => f x ^ 2) μ)
    {a meanWeight hawkingCorner fillCorner : ℝ} (ha : a ≠ 0) (hweight : meanWeight ≠ 0)
    (hroot : (∫ x, f x ∂μ) = 1)
    (hH : (∫ x, f x ^ 2 ∂μ) = 1 + (hawkingCorner - fillCorner) * meanWeight / a) :
    hawkingCorner - fillCorner = a / meanWeight * (∫ x, (f x - 1) ^ 2 ∂μ) := by
  exact LocalProof.corner_threshold_gap μ f hf hsq ha hweight hroot hH
