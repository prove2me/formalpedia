-- Prove2me | solution 1 for Auto.aux_shortLong_finset_log_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:49:48.096615+00:00
-- url     : https://prove2.me/submissions/8f692e40-2ad9-4e69-b082-5c5ecd0d40cf

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(κ : Finset ℤ) (g : ℤ → ℝ → ℝ≥0∞)
    (hg : ∀ k ∈ κ, AEMeasurable (g k) (volume.restrict (Set.Icc (1 : ℝ) 2)))
    (B : ℝ≥0∞)
    (hpoint : ∀ᵐ t ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
      ∑ k ∈ κ, g k t ≤ B) :
    (∑ k ∈ κ, ∫⁻ t in Set.Icc (1 : ℝ) 2,
      g k t * ENNReal.ofReal t⁻¹) ≤ B := by
  have hmeas : ∀ k ∈ κ, AEMeasurable (fun t => g k t * ENNReal.ofReal t⁻¹)
      (volume.restrict (Set.Icc (1 : ℝ) 2)) := fun k hk =>
    (hg k hk).mul (by fun_prop)
  rw [← lintegral_finset_sum' κ hmeas]
  calc (∫⁻ t in Set.Icc (1 : ℝ) 2, ∑ k ∈ κ, g k t * ENNReal.ofReal t⁻¹)
      ≤ ∫⁻ _ in Set.Icc (1 : ℝ) 2, B := by
        apply lintegral_mono_ae
        filter_upwards [hpoint, ae_restrict_mem measurableSet_Icc] with t ht htm
        have hle : ENNReal.ofReal t⁻¹ ≤ 1 := by
          rw [ENNReal.ofReal_le_one]; exact inv_le_one_of_one_le₀ htm.1
        calc ∑ k ∈ κ, g k t * ENNReal.ofReal t⁻¹ ≤ ∑ k ∈ κ, g k t * 1 :=
              Finset.sum_le_sum (fun k _ => by gcongr)
          _ = ∑ k ∈ κ, g k t := by simp
          _ ≤ B := ht
    _ = B := by simp; norm_num
