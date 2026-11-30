-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AFinalRepair.lpNorm_kernelGradientVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:40:13.915258+00:00
-- url     : https://prove2.me/submissions/1165e200-c431-449a-9b72-fc91bdcc687b

import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Mathlib.Analysis.InnerProductSpace.NormPow
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Theorems.hex_17.hex_7a.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_powerDualityMap
import Theorems.hex_58.hex_a6.Thm_O3_Experimental_lpNorm_rpow_eq_lpPower
import Theorems.hex_77.hex_27.Thm_O3_Stage2RouteB_lpNorm_rpow_eq_lpPower
import Theorems.hex_1e.hex_70.Thm_O3_Stage2RouteB_lpNorm_scalar_mul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_9c.hex_9f.Thm_O3_lpPower_nonneg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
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
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AFinalRepair
open S5ARepair
namespace V7.Stage5AboveTwoLower.S5AFinalRepair
theorem _root_.solution {r theta : ℝ} (hr : 2 < r)
    (htheta : 1 < theta) {d : ℕ} (x : Point d) :
    O3.lpNorm (O3.conjugateExponent r) (kernelGradientVector r theta x) =
      4 * theta * O3.lpNorm r x ^ (2 * theta - 1) := by
  by_cases hx : x = 0
  · subst x
    have hJ : O3.powerDualityMap r (0 : Point d) = 0 := by
      ext i
      simp [O3.powerDualityMap]
    rw [kernelGradientVector, hJ, smul_zero]
    rw [O3.lpNorm_zero (lt_trans zero_lt_one
      (O3.one_lt_conjugateExponent (by linarith : 1 < r)))]
    rw [O3.lpNorm_zero (by linarith : 0 < r)]
    rw [Real.zero_rpow (by linarith : 2 * theta - 1 ≠ 0)]
    ring
  · have hn : 0 < O3.lpNorm r x := O3.lpNorm_pos_of_ne_zero hx
    have hpow := O3.Stage2RouteB.lpNorm_rpow_eq_lpPower
      (p := r) (by linarith : r ≠ 0) x
    change O3.lpNorm (O3.conjugateExponent r)
      (fun i ↦ (4 * theta * O3.lpPower r x ^ (2 * theta / r - 1)) *
        O3.powerDualityMap r x i) = _
    rw [O3.Stage2RouteB.lpNorm_scalar_mul
      (O3.one_lt_conjugateExponent (by linarith : 1 < r) |>.trans' zero_lt_one)]
    rw [lpNorm_powerDualityMap (by linarith : 1 < r)]
    rw [abs_mul, abs_of_pos (mul_pos (by positivity) (by linarith : 0 < theta))]
    rw [abs_of_nonneg (Real.rpow_nonneg (O3.lpPower_nonneg r x) _)]
    rw [← hpow]
    rw [← Real.rpow_mul hn.le]
    rw [mul_assoc, ← Real.rpow_add hn]
    congr 1
    field_simp [ne_of_gt (by linarith : 0 < r)]
    ring
end V7.Stage5AboveTwoLower.S5AFinalRepair
