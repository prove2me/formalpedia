-- Prove2me | solution 1 for Auto.KkerL1_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:06:54.9378+00:00
-- url     : https://prove2.me/submissions/3466a192-1aec-4a04-a2e9-b7a70ed2ed75

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_58.hex_b3.Thm_Auto_lintegral_enorm_Kker_le
public import Theorems.hex_76.hex_f5.Thm_Auto_continuous_Kker
public import Theorems.hex_b1.hex_4d.Thm_Auto_lintegral_enorm_psiPer_lt_top

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
namespace Auto
theorem _root_.solution (s : ℕ) : KkerL1 s ≤ psiL1 := by
  have hint : IntervalIntegrable (fun θ : ℝ ↦ ‖Kker s θ‖) volume 0 1 :=
    ((continuous_Kker s).norm).intervalIntegrable _ _
  have hEq : KkerL1 s = (∫⁻ θ in Set.Ioc (0:ℝ) 1, ‖Kker s θ‖ₑ).toReal := by
    rw [KkerL1, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ norm_nonneg _)
      (((continuous_Kker s).norm).aestronglyMeasurable)]
    congr 1
    refine lintegral_congr fun θ ↦ ?_
    rw [← ofReal_norm]
  rw [hEq, psiL1]
  exact ENNReal.toReal_mono (ne_of_lt lintegral_enorm_psiPer_lt_top)
    (lintegral_enorm_Kker_le s)
end Auto
