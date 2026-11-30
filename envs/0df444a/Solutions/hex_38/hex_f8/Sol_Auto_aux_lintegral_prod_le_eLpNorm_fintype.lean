-- Prove2me | solution 1 for Auto.aux_lintegral_prod_le_eLpNorm_fintype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:41.569809+00:00
-- url     : https://prove2.me/submissions/2e7d2805-024f-4a1a-951d-360b09ddce3e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] (μ : Measure α) (hι : 0 < Fintype.card ι)
    (f : ι → α → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ) :
    ∫⁻ x, ∏ i, f i x ∂μ ≤ ∏ i, eLpNorm (f i) (Fintype.card ι : ℝ≥0∞) μ := by
  let r : ℝ := Fintype.card ι
  have hr : r ≠ 0 := by
    simpa [r] using
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hι) : (Fintype.card ι : ℝ) ≠ 0)
  have hp : ∑ _i : ι, r⁻¹ = 1 := by
    simp [r, hr]
  have hp_nonneg : ∀ i : ι, 0 ≤ r⁻¹ := fun _ => inv_nonneg.mpr (by positivity)
  have hholder :
      ∫⁻ x, ∏ i, ((f i x) ^ r) ^ r⁻¹ ∂μ ≤
        ∏ i, (∫⁻ x, f i x ^ r ∂μ) ^ r⁻¹ := by
    simpa using ENNReal.lintegral_prod_norm_pow_le (ι := ι) (μ := μ) Finset.univ
      (f := fun i x => (f i x) ^ r)
      (fun i _ => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hf i))
      (p := fun _ => r⁻¹) hp (fun i _ => hp_nonneg i)
  have hnorm (i : ι) :
      (∫⁻ x, f i x ^ r ∂μ) ^ r⁻¹ = eLpNorm (f i) (Fintype.card ι : ℝ≥0∞) μ := by
    symm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal]
    · simp [r]
    · simpa [r] using hr
    · exact ENNReal.coe_ne_top
  calc
    (∫⁻ x, ∏ i, f i x ∂μ) =
        ∫⁻ x, ∏ i, ((f i x) ^ r) ^ r⁻¹ ∂μ := by
          apply lintegral_congr
          intro x
          simp [← ENNReal.rpow_mul, hr]
    _ ≤ ∏ i, (∫⁻ x, f i x ^ r ∂μ) ^ r⁻¹ := hholder
    _ = ∏ i, eLpNorm (f i) (Fintype.card ι : ℝ≥0∞) μ := by
      apply Finset.prod_congr rfl
      intro i _
      exact hnorm i
end Auto
