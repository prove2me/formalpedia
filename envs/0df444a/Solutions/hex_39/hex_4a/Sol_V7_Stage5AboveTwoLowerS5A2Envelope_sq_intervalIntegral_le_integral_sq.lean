-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.sq_intervalIntegral_le_integral_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:44:34.898169+00:00
-- url     : https://prove2.me/submissions/b4c0fe65-8f73-4b43-aa7f-439e6fed4985

import Definitions.hex_c9.hex_80.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelHessianStructure
import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped Interval
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (X : ℝ → ℝ)
    (hX : Continuous X) :
    (∫ t in (0 : ℝ)..1, X t) ^ (2 : ℕ) ≤
      ∫ t in (0 : ℝ)..1, (X t) ^ (2 : ℕ) := by
  let I : ℝ := ∫ t in (0 : ℝ)..1, X t
  have hcenter : Continuous (fun t ↦ (X t - I) ^ (2 : ℕ)) :=
    (hX.sub continuous_const).pow 2
  have hnon : 0 ≤ ∫ t in (0 : ℝ)..1, (X t - I) ^ (2 : ℕ) :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num)
      (fun t ↦ sq_nonneg (X t - I))
  have hXint : IntervalIntegrable X MeasureTheory.volume 0 1 :=
    hX.intervalIntegrable _ _
  have hXsqint : IntervalIntegrable (fun t ↦ (X t) ^ (2 : ℕ))
      MeasureTheory.volume 0 1 := hX.pow 2 |>.intervalIntegrable _ _
  have hconstint : IntervalIntegrable (fun _ : ℝ ↦ I)
      MeasureTheory.volume 0 1 := intervalIntegrable_const
  have hcrossint : IntervalIntegrable (fun t ↦ 2 * I * X t)
      MeasureTheory.volume 0 1 := hXint.const_mul (2 * I)
  have hrewrite : (fun t ↦ (X t - I) ^ (2 : ℕ)) =
      fun t ↦ X t ^ (2 : ℕ) - 2 * I * X t + I ^ (2 : ℕ) := by
    funext t
    ring
  rw [hrewrite, intervalIntegral.integral_add
      (hXsqint.sub hcrossint)
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ ↦ I ^ (2 : ℕ)) MeasureTheory.volume 0 1),
    intervalIntegral.integral_sub hXsqint hcrossint,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnon
  dsimp [I] at hnon ⊢
  norm_num at hnon ⊢
  nlinarith
end V7.Stage5AboveTwoLowerS5A2Envelope
