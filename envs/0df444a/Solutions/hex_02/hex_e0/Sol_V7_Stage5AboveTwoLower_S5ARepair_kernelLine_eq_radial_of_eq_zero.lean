-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.kernelLine_eq_radial_of_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:39:31.46742+00:00
-- url     : https://prove2.me/submissions/0658c0d0-9346-4410-a8dc-c89b6fb1ce37

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ae.hex_18.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_eq_norm_power
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
open O3.Stage2RouteA
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {r theta : ℝ}
    (hr : 1 ≤ r) (x h : Point d) (t : ℝ) (hz : x + t • h = 0) :
    kernelLine r theta x h = fun s : ℝ ↦
      2 * (lpNorm r h) ^ (2 * theta) * |s - t| ^ (2 * theta) := by
  funext s
  have hvec : x + s • h = (s - t) • h := by
    funext i
    have hzi := congrFun hz i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hzi ⊢
    linarith
  rw [kernelLine, hvec,
    Stage5AboveTwoLower.lowerKernelPhi_eq_norm_power (by linarith : r ≠ 0)]
  change 2 * (O3.lpNorm r ((s - t) • h)) ^ (2 * theta) = _
  have hnorm := O3.Stage2RouteC.lpNorm_smul (p := r) hr (s - t) h
  rw [hnorm]
  rw [Real.mul_rpow (abs_nonneg (s - t)) (O3.lpNorm_nonneg r h)]
  ring
end V7.Stage5AboveTwoLower.S5ARepair
