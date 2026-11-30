-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.hasDerivAt_kernelLine_radialGradient_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:44.978277+00:00
-- url     : https://prove2.me/submissions/a50ce660-959f-40e0-87c0-6855c62ea460

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Theorems.hex_1f.hex_4a.Thm_O3_Stage2RouteA_hasDerivAt_scalarJ_above_two
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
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
    (htheta : 1 < theta) (h : Point d) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 4 * theta * (lpNorm r h) ^ (2 * theta) *
        O3.Experimental.scalarJ (2 * theta) (s - t)) 0 t := by
  have hsub : HasDerivAt ((· - t) : ℝ → ℝ) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hjOuter := O3.Stage2RouteA.hasDerivAt_scalarJ_above_two
    (by nlinarith : 2 < 2 * theta) (u := (0 : ℝ))
  have hj := hjOuter.comp_of_eq t hsub (by simp)
  simp only [abs_zero] at hj
  have hpow : (0 : ℝ) ^ (2 * theta - 2) = 0 := by
    rw [Real.zero_rpow (by nlinarith : 2 * theta - 2 ≠ 0)]
  rw [hpow] at hj
  norm_num at hj
  simpa only [Function.comp_apply, mul_assoc, mul_zero] using hj.const_mul
    (4 * theta * (lpNorm r h) ^ (2 * theta))
end V7.Stage5AboveTwoLower.S5ARepair
