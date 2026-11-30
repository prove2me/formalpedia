-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AHessianContinuity.abs_kernelHessianCoord_second_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:41:24.326259+00:00
-- url     : https://prove2.me/submissions/0e70efbc-d2d7-4166-a92b-781eb2966bfb

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Theorems.hex_a7.hex_8e.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_lpPower_rpow_eq_lpNorm_rpow_of_ne_zero
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_9c.hex_9f.Thm_O3_lpPower_nonneg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_92.hex_63.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_apply_le_lpNorm
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) {d : ℕ}
    (x h : Point d) (hx : x ≠ 0) (i : Fin d) :
    |((4 * theta * O3.lpPower r x ^ (2 * theta / r - 1)) •
      ((r - 1) * |x i| ^ (r - 2)) •
        (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ)) h| ≤
      (4 * theta * (r - 1)) * O3.lpNorm r x ^ (2 * theta - 2) * ‖h‖ := by
  have hn : 0 < O3.lpNorm r x := O3.lpNorm_pos_of_ne_zero hx
  have hxi := norm_apply_le_lpNorm (d := d) (by linarith : 1 ≤ r) x i
  have hcoord : |x i| ^ (r - 2) ≤ O3.lpNorm r x ^ (r - 2) :=
    Real.rpow_le_rpow (abs_nonneg _) hxi (by linarith)
  have hpower : O3.lpPower r x ^ (2 * theta / r - 1) =
      O3.lpNorm r x ^ (r * (2 * theta / r - 1)) :=
    lpPower_rpow_eq_lpNorm_rpow_of_ne_zero (by linarith : r ≠ 0) x hx
  have hhi : |h i| ≤ ‖h‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm h i
  have hcoef0 : 0 ≤ 4 * theta * (r - 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hpow10 : 0 ≤ O3.lpNorm r x ^ (r * (2 * theta / r - 1)) :=
    Real.rpow_nonneg (O3.lpNorm_nonneg r x) _
  have hpow20 : 0 ≤ O3.lpNorm r x ^ (r - 2) :=
    Real.rpow_nonneg (O3.lpNorm_nonneg r x) _
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by linarith : 0 < theta),
    abs_of_nonneg (Real.rpow_nonneg (O3.lpPower_nonneg r x) _), hpower,
    abs_of_pos (by linarith : 0 < r - 1),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (x i)) _)]
  rw [show
    4 * theta * O3.lpNorm r x ^ (r * (2 * theta / r - 1)) *
        ((r - 1) * |x i| ^ (r - 2) * |h i|) =
      4 * theta * (r - 1) * O3.lpNorm r x ^ (r * (2 * theta / r - 1)) *
        |x i| ^ (r - 2) * |h i| by ring]
  calc
    4 * theta * (r - 1) * O3.lpNorm r x ^ (r * (2 * theta / r - 1)) *
          |x i| ^ (r - 2) * |h i| ≤
        4 * theta * (r - 1) * O3.lpNorm r x ^ (r * (2 * theta / r - 1)) *
          O3.lpNorm r x ^ (r - 2) * ‖h‖ := by gcongr
    _ = (4 * theta * (r - 1)) * O3.lpNorm r x ^ (2 * theta - 2) * ‖h‖ := by
      rw [show
        4 * theta * (r - 1) * O3.lpNorm r x ^ (r * (2 * theta / r - 1)) *
            O3.lpNorm r x ^ (r - 2) * ‖h‖ =
          (4 * theta * (r - 1)) *
            (O3.lpNorm r x ^ (r * (2 * theta / r - 1)) *
              O3.lpNorm r x ^ (r - 2)) * ‖h‖ by ring]
      rw [← Real.rpow_add hn]
      congr 2
      field_simp [ne_of_gt (by linarith : 0 < r)]
      ring
end V7.Stage5AboveTwoLower.S5AHessianContinuity
