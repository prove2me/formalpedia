-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.shiftedLpNorm_convex_oneLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:10:30.031331+00:00
-- url     : https://prove2.me/submissions/fd9c3d69-906e-4f05-b7af-6dd25a37acc5

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d3.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_convexOn_lpNorm
import Theorems.hex_d7.hex_57.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_add_le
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
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p c : ℝ} (hp : 1 ≤ p) :
    O3.IsConvexObjective (fun x : Point d => lpNorm p x - c) ∧
      IsOneLipschitz p (fun x : Point d => lpNorm p x - c) := by
  constructor
  · unfold O3.IsConvexObjective
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hn := (convexOn_lpNorm (d := d) hp).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hc := congrArg (fun z : ℝ => z * c) hab
    simp only [smul_eq_mul] at hn ⊢
    nlinarith
  · intro x y
    have hxy := lpNorm_add_le hp (x - y) y
    have hyx := lpNorm_add_le hp (y - x) x
    have hneg : lpNorm p (y - x) = lpNorm p (x - y) := by
      rw [show y - x = -(x - y) by module]
      change O3.lpNorm p (-(x - y)) = O3.lpNorm p (x - y)
      simpa using O3.Stage2RouteC.lpNorm_smul hp (-1 : ℝ) (x - y)
    rw [show x - y + y = x by module] at hxy
    rw [show y - x + x = y by module, hneg] at hyx
    rw [show lpNorm p x - c - (lpNorm p y - c) =
      lpNorm p x - lpNorm p y by ring]
    exact abs_le.2 ⟨by linarith, by linarith⟩
end V7.Stage5AboveTwoLowerS5A2Envelope
