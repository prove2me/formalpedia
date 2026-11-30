-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.fullShape_kinds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:14:59.067891+00:00
-- url     : https://prove2.me/submissions/e1da7df9-5e5d-4f5f-b366-73b6664ab44e

import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
import Definitions.hex_45.hex_1f.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Ledger
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_58.hex_ab.Thm_V7_Stage4AboveTwoFinalTrial_alpha_row
import Theorems.hex_39.hex_77.Thm_V7_Stage4AboveTwoFinalTrial_coeffB_zero
import Theorems.hex_5e.hex_23.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_zero
import Theorems.hex_b3.hex_fb.Thm_V7_Stage4AboveTwoFinalTrial_dualQ_zero
import Theorems.hex_4d.hex_61.Thm_V7_Stage4AboveTwoFinalTrial_dualR_zero
import Theorems.hex_c6.hex_70.Thm_V7_Stage4AboveTwoFinalTrial_increment_at
import Theorems.hex_11.hex_4f.Thm_V7_Stage4AboveTwoFinalTrial_increment_of_lt
import Theorems.hex_2a.hex_89.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoObs_zero
import Theorems.hex_d0.hex_87.Thm_V7_Stage4AboveTwoFinalTrial_primalState_zero
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.alpha_row
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffB_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffC_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualQ_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualR_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.phaseTwoObs_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.primalState_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_of_lt



set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution
    (hshape : FullShape p eps M D x0 oracle report m₁ m₂) :
    CheckedGuardsHaveKinds report [.cocoercivity] := by
  intro check hcheck
  cases hshape with
  | primalSuccess m hm0 hmn hsmall hprior =>
      simp only [phaseOneChecks, List.mem_map] at hcheck
      rcases hcheck with ⟨k, hk, rfl⟩
      simp [cocoCheck]
  | primalScale m hm0 hmn hprior hlarge hfail =>
      simp only [phaseOneChecks, List.mem_map] at hcheck
      rcases hcheck with ⟨k, hk, rfl⟩
      simp [cocoCheck]
  | dualSuccess m hm0 hmn hP hQ hsmall =>
      simp only [allChecks, List.mem_append] at hcheck
      rcases hcheck with hcheck | hcheck
      · simp only [phaseOneChecks, List.mem_map] at hcheck
        rcases hcheck with ⟨k, hk, rfl⟩
        simp [cocoCheck]
      · simp only [phaseTwoChecks, List.mem_map] at hcheck
        rcases hcheck with ⟨k, hk, rfl⟩
        simp [cocoCheck]
  | dualScale m hm0 hmn hP hQ hlarge hfail =>
      simp only [allChecks, List.mem_append] at hcheck
      rcases hcheck with hcheck | hcheck
      · simp only [phaseOneChecks, List.mem_map] at hcheck
        rcases hcheck with ⟨k, hk, rfl⟩
        simp [cocoCheck]
      · simp only [phaseTwoChecks, List.mem_map] at hcheck
        rcases hcheck with ⟨k, hk, rfl⟩
        simp [cocoCheck]
  | radius hP hQ hlarge =>
      simp only [allChecks, List.mem_append] at hcheck
      rcases hcheck with hcheck | hcheck
      · simp only [phaseOneChecks, List.mem_map] at hcheck
        rcases hcheck with ⟨k, hk, rfl⟩
        simp [cocoCheck]
      · simp only [phaseTwoChecks, List.mem_map] at hcheck
        rcases hcheck with ⟨k, hk, rfl⟩
        simp [cocoCheck]
end V7.Stage4AboveTwoFinalTrial
