-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.localSmoothingValue_supporting_of_minimizers
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:49:48.711029+00:00
-- url     : https://prove2.me/submissions/02c4528e-74ff-46cb-8018-892098848092

import Definitions.hex_f9.hex_df.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelConvexity
import Definitions.hex_7c.hex_9c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeSupport
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_30.hex_e2.Thm_O3_Stage2RouteD_pairing_add_right
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_01.hex_10.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_minimizer_supporting_inequality
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_1d.hex_28.Thm_V7_Stage5AboveTwoLower_S5ARepair_localSmoothingValue_eq_of_minimizer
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
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (kernel : SmoothingKernelData p d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hconvPhi : O3.IsConvexObjective kernel.phi)
    (hgradPhi : O3.IsCoordinateGradient kernel.phi kernel.gradPhi)
    {x z v w : Point d}
    (hv : IsInfimalMinimizer kernel chi ell x v)
    (hw : IsInfimalMinimizer kernel chi ell z w) :
    localSmoothingValue kernel chi ell x +
        O3.pairing (-kernel.gradPhi ((1 / chi) • v)) (z - x) ≤
      localSmoothingValue kernel chi ell z := by
  let u : Point d := (1 / chi) • v
  let uw : Point d := (1 / chi) • w
  let g : Point d := -kernel.gradPhi u
  have hell := minimizer_supporting_inequality kernel hchi ell hconv hgradPhi hv
    (z + w)
  have hfirstPhi := O3.Stage3Anchor.firstOrderConvex_of_coordinateGradient
    hconvPhi hgradPhi
  have hphi := hfirstPhi u uw
  have hvValue := localSmoothingValue_eq_of_minimizer kernel chi ell x v hv
  have hwValue := localSmoothingValue_eq_of_minimizer kernel chi ell z w hw
  have hscaleV : v = chi • u := by
    dsimp [u]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hchi.ne']
  have hscaleW : w = chi • uw := by
    dsimp [uw]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hchi.ne']
  have hdisp : z + w - (x + v) = (z - x) + chi • (uw - u) := by
    rw [hscaleV, hscaleW]
    module
  rw [hvValue, hwValue]
  unfold smoothingCost
  change ell (x + v) + chi * kernel.phi u +
      O3.pairing g (z - x) ≤ ell (z + w) + chi * kernel.phi uw
  change ell (x + v) + O3.pairing g (z + w - (x + v)) ≤ ell (z + w) at hell
  rw [hdisp, O3.Stage2RouteD.pairing_add_right,
    O3.Stage2RouteD.pairing_smul_right] at hell
  change kernel.phi u + O3.pairing (kernel.gradPhi u) (uw - u) ≤
    kernel.phi uw at hphi
  dsimp [g] at hell ⊢
  have hneg : O3.pairing (-kernel.gradPhi u) (uw - u) =
      -O3.pairing (kernel.gradPhi u) (uw - u) := by
    simp [O3.pairing]
  rw [hneg] at hell
  nlinarith
end V7.Stage5AboveTwoLowerS5A2Envelope
