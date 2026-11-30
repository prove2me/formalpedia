-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.piece_eq_global
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:28:17.17795+00:00
-- url     : https://prove2.me/submissions/4ce4b6d9-d93d-4b4c-b762-3ac3b10ce4f7

import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_84.hex_d8.Thm_V7_Stage5AboveTwoLowerS5F_prefix_lengths
import Theorems.hex_4d.hex_59.Thm_V7_Stage5AboveTwoLowerS5F_prefix_sigma_getD
import Theorems.hex_61.hex_18.Thm_V7_Stage5AboveTwoLowerS5F_prefix_xi_getD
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
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_succ
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (P : PrefixParameters p d T) (t i : ℕ) (hit : i ≤ t)
    (x : Point d) :
    piece P (prefixState P t) t i x =
      xi P i * x (sigma P i) - (i : ℝ) * P.delta := by
  dsimp [piece]
  by_cases hi : i < t
  · have hsiglen : i < (prefixState P t).sigmaPrefix.length := by
      simpa [(prefix_lengths P t).1] using hi
    have hxilen : i < (prefixState P t).xiPrefix.length := by
      simpa [(prefix_lengths P t).2.1] using hi
    rw [List.getD_append _ _ _ _ hxilen, List.getD_append _ _ _ _ hsiglen]
    rw [prefix_xi_getD hi, prefix_sigma_getD hi]
  · have hitEq : i = t := by omega
    subst i
    have hsiglen := (prefix_lengths P t).1
    have hxilen := (prefix_lengths P t).2.1
    rw [List.getD_append_right _ _ _ _ hxilen.le,
      List.getD_append_right _ _ _ _ hsiglen.le]
    rw [hxilen, hsiglen]
    simp [xi, sigma]
end V7.Stage5AboveTwoLowerS5F
