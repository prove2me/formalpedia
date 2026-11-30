-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.hasFDerivAt_kernelGradientVector_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:46:50.874046+00:00
-- url     : https://prove2.me/submissions/29ba2990-1df2-4ee8-8564-5f4c5a862258

import Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_1f.hex_4a.Thm_O3_Stage2RouteA_hasDerivAt_scalarJ_above_two
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_33.hex_c5.Thm_O3_lpPower_pos_of_ne_zero
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_65.hex_5c.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasFDerivAt_lpPower
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply


attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (x : Point d) (hx : x ≠ 0) :
    HasFDerivAt (kernelGradientVector r theta)
      (kernelHessian r theta x) x := by
  have hS : O3.lpPower r x ≠ 0 := (O3.lpPower_pos_of_ne_zero hx).ne'
  have hpow := (hasFDerivAt_lpPower (by linarith : 1 < r) x).rpow_const
    (Or.inl hS) (p := 2 * theta / r - 1)
  change HasFDerivAt
    (fun y : Point d ↦
      (4 * theta * (O3.lpPower r y) ^ (2 * theta / r - 1)) •
        O3.powerDualityMap r y)
    (ContinuousLinearMap.pi (fun i ↦ kernelHessianCoord r theta x i)) x
  rw [hasFDerivAt_pi]
  intro i
  have hscalar : HasFDerivAt
      (fun y : Point d ↦ O3.Experimental.scalarJ r (y i))
      (((r - 1) * |x i| ^ (r - 2)) •
        (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ)) x := by
    have hs := (O3.Stage2RouteA.hasDerivAt_scalarJ_above_two hr (u := x i)).hasFDerivAt
    have hc := hs.comp x
      (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ).hasFDerivAt
    apply hc.congr_fderiv
    ext h
    simp [ContinuousLinearMap.toSpanSingleton_apply]
    ring
  have hprod := hpow.mul hscalar
  have hscaled := hprod.const_mul (4 * theta)
  change HasFDerivAt
    (fun y : Point d ↦
      (4 * theta * (O3.lpPower r y) ^ (2 * theta / r - 1)) *
        O3.Experimental.scalarJ r (y i))
    (ContinuousLinearMap.proj i ∘L kernelHessian r theta x) x
  have hfun :
      (fun y : Point d ↦
        (4 * theta * O3.lpPower r y ^ (2 * theta / r - 1)) *
          O3.Experimental.scalarJ r (y i)) =
      fun y : Point d ↦ 4 * theta *
        (((fun z : Point d ↦ O3.lpPower r z ^ (2 * theta / r - 1)) *
          fun z : Point d ↦ O3.Experimental.scalarJ r (z i)) y) := by
    funext y
    change (4 * theta * O3.lpPower r y ^ (2 * theta / r - 1)) *
      O3.Experimental.scalarJ r (y i) =
      4 * theta * (O3.lpPower r y ^ (2 * theta / r - 1) *
        O3.Experimental.scalarJ r (y i))
    ring
  rw [hfun]
  apply hscaled.congr_fderiv
  ext h
  simp [kernelHessian, kernelHessianCoord]
  ring
end V7.Stage5AboveTwoLower.S5ARepair
