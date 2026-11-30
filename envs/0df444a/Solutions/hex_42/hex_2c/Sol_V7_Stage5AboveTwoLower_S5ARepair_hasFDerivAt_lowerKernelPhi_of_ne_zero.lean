-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.hasFDerivAt_lowerKernelPhi_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:46:48.009883+00:00
-- url     : https://prove2.me/submissions/1dabed75-ade3-429f-8413-b65aa6b35be5

import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_65.hex_5c.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasFDerivAt_lpPower
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_33.hex_c5.Thm_O3_lpPower_pos_of_ne_zero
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


attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {r theta : ℝ}
    (hr : 1 < r) (x : Point d) (hx : x ≠ 0) :
    HasFDerivAt (lowerKernelPhi r theta) (kernelFDeriv r theta x) x := by
  have hr0 : r ≠ 0 := by linarith
  have hS : O3.lpPower r x ≠ 0 := (O3.lpPower_pos_of_ne_zero hx).ne'
  have hp := (hasFDerivAt_lpPower hr x).rpow_const
    (Or.inl hS) (p := 2 * theta / r)
  have hscaled := hp.const_mul 2
  apply hscaled.congr_fderiv
  ext h
  simp only [kernelFDeriv, pairingCLM_apply, kernelGradientVector,
    O3.pairing, Pi.smul_apply, smul_eq_mul]
  rw [lpPowerFDeriv]
  simp only [smul_apply, smul_eq_mul, pairingCLM_apply]
  rw [O3.pairing]
  field_simp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end V7.Stage5AboveTwoLower.S5ARepair
