-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.lpNorm_supporting_vector_dual_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:54:53.778973+00:00
-- url     : https://prove2.me/submissions/d3259335-5e13-4146-beda-636693891532

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_84.hex_1e.Thm_O3_pairing_le_lpNorm_mul
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d7.hex_57.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_add_le
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_fd.hex_81.Thm_V7_normingDirection_correct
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
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 1 < p)
    {y g : Point d} (hy : y ≠ 0)
    (hsupport : ∀ z : Point d,
      lpNorm p y + O3.pairing g (z - y) ≤ lpNorm p z) :
    lpNorm (conjugateExponent p) g = 1 := by
  have hynorm : 0 < lpNorm p y := O3.lpNorm_pos_of_ne_zero hy
  have hpairLower : lpNorm p y ≤ O3.pairing g y := by
    have h := hsupport 0
    have hzero : lpNorm p (0 : Point d) = 0 :=
      O3.lpNorm_zero (by linarith : 0 < p)
    have hneg : O3.pairing g ((0 : Point d) - y) = -O3.pairing g y := by
      simp [O3.pairing]
    rw [hzero, hneg] at h
    linarith
  have hholder := O3.pairing_le_lpNorm_mul
    (O3.holderConjugate_conjugateExponent hp).symm g y
  have hlower : 1 ≤ lpNorm (conjugateExponent p) g := by
    nlinarith [O3.lpNorm_nonneg (conjugateExponent p) g]
  have hgNorm : 0 < lpNorm (conjugateExponent p) g := lt_of_lt_of_le zero_lt_one hlower
  obtain ⟨hwNorm, hwPair⟩ := V7.normingDirection_correct p hp d g hgNorm
  let w := normingDirection (conjugateExponent p) g
  have hsupportW := hsupport (y + w)
  have htriangle := lpNorm_add_le hp.le y w
  have hsub : y + w - y = w := by module
  rw [hsub] at hsupportW
  change lpNorm p y + pairing g w ≤ lpNorm p (y + w) at hsupportW
  change lpNorm p (y + w) ≤ lpNorm p y + lpNorm p w at htriangle
  change lpNorm p w = 1 at hwNorm
  change pairing g w = lpNorm (conjugateExponent p) g at hwPair
  rw [hwPair] at hsupportW
  rw [hwNorm] at htriangle
  have hupper : lpNorm (conjugateExponent p) g ≤ 1 := by linarith
  exact le_antisymm hupper hlower
end V7.Stage5AboveTwoLowerS5A2Envelope
