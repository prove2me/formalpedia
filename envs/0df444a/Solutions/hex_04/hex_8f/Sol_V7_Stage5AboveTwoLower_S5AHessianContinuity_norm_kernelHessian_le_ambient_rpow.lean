-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AHessianContinuity.norm_kernelHessian_le_ambient_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:49:03.537795+00:00
-- url     : https://prove2.me/submissions/ccca9062-94d6-4a87-a470-bdf48e0c274a

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Theorems.hex_55.hex_41.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_hessianCoordConstant_nonneg
import Theorems.hex_c3.hex_f0.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_norm_kernelHessian_le_lpNorm_rpow
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_ed.hex_2e.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpAmbientConstant_nonneg
import Theorems.hex_5f.hex_dd.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_le_ambientConstant


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ}
    (x : Point d) :
    ‖kernelHessian r theta x‖ ≤
      hessianAmbientConstant r theta d * ‖x‖ ^ (2 * theta - 2) := by
  have hlp := lpNorm_le_ambientConstant (d := d) (by linarith : 1 ≤ r) x
  have hrpow := Real.rpow_le_rpow (O3.lpNorm_nonneg r x) hlp
    (by linarith : 0 ≤ 2 * theta - 2)
  have hcoordC : 0 ≤ hessianCoordConstant r theta d :=
    hessianCoordConstant_nonneg hr htheta
  calc
    ‖kernelHessian r theta x‖ ≤
        hessianCoordConstant r theta d * O3.lpNorm r x ^ (2 * theta - 2) :=
      norm_kernelHessian_le_lpNorm_rpow hr htheta htr x
    _ ≤ hessianCoordConstant r theta d *
        (lpAmbientConstant r d * ‖x‖) ^ (2 * theta - 2) := by gcongr
    _ = hessianAmbientConstant r theta d * ‖x‖ ^ (2 * theta - 2) := by
      rw [Real.mul_rpow (lpAmbientConstant_nonneg r d) (norm_nonneg x)]
      unfold hessianAmbientConstant
      ring
end V7.Stage5AboveTwoLower.S5AHessianContinuity
