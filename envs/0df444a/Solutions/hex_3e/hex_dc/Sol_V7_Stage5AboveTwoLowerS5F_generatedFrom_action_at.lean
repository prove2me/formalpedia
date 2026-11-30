-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.generatedFrom_action_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:56:26.988365+00:00
-- url     : https://prove2.me/submissions/2d32b90a-1bda-46ce-b7b2-f592b7802b09

import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
import Definitions.hex_1b.hex_b8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LocalTrialAdapter
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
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
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_succ
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (trial : LocalTrial d) {state : trial.State}
    {trace : List (Observation d)} (fallback : Point d)
    (hgen : TrialGeneratedFrom trial state trace)
    {k : ℕ} (hk : k < trace.length) :
    trialActionPoint trial (replayTrial trial state (trace.take k)) fallback =
      (trace.get ⟨k, hk⟩).point := by
  induction trace generalizing state k with
  | nil => simp at hk
  | cons obs rest ih =>
      cases hact : trial.action state with
      | finish guards outcome =>
          simp only [TrialGeneratedFrom] at hgen
          rw [hact] at hgen
          contradiction
      | query point nextState =>
          have hgen' : obs.point = point ∧
              TrialGeneratedFrom trial (nextState obs) rest := by
            simp only [TrialGeneratedFrom] at hgen
            rw [hact] at hgen
            exact hgen
          have hpoint : obs.point = point := hgen'.1
          have hrest : TrialGeneratedFrom trial (nextState obs) rest := hgen'.2
          cases k with
          | zero => simp [replayTrial, trialActionPoint, hact, hpoint]
          | succ k =>
              have hkrest : k < rest.length := by simpa using hk
              simpa [replayTrial, trialActionPoint, hact] using
                ih hrest hkrest
end V7.Stage5AboveTwoLowerS5F
