-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_coordinateGradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:36:28.206051+00:00
-- url     : https://prove2.me/submissions/e2a48306-0cc8-48ee-bdc8-27072f18ab48

import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
import Definitions.hex_0c.hex_9f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Closure
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_13.hex_fc.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairSelectedOracle_coordinateGradient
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
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    SmoothingCoordinateGradientCore (repairKernel p d) := by
  intro chi hchi ell hconv hlip
  simpa [repairKernel, repairSelectedOracle] using
    (repairSelectedOracle_coordinateGradient hp hd hchi ell hconv hlip)
end V7.Stage5AboveTwoLowerS5A2Envelope
