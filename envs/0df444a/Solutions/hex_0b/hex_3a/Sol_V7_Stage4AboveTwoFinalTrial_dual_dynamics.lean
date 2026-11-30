-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.dual_dynamics
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:27:16.955606+00:00
-- url     : https://prove2.me/submissions/905ef246-a94a-4ce6-861c-42b9148595c9

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
import Theorems.hex_b3.hex_fb.Thm_V7_Stage4AboveTwoFinalTrial_dualQ_zero
import Theorems.hex_4d.hex_61.Thm_V7_Stage4AboveTwoFinalTrial_dualR_zero
import Theorems.hex_a3.hex_10.Thm_V7_Stage4AboveTwoFinalTrial_dualQ_succ
import Theorems.hex_1d.hex_66.Thm_V7_Stage4AboveTwoFinalTrial_dualR_succ
import Theorems.hex_ae.hex_11.Thm_V7_Stage4AboveTwoFinalTrial_antiDiagonal_alpha
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_1f.hex_2c.Thm_V7_Stage3BelowTwoS3F_antiDiagonal_alpha
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_06.hex_e3.Thm_V7_Stage3BelowTwoS3F_coefficient_assumptions
import Theorems.hex_d5.hex_fe.Thm_V7_Stage3BelowTwoS3F_dualQ_succ
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_5b.hex_67.Thm_V7_Stage3BelowTwoS3F_dualR_succ
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_58.hex_ab.Thm_V7_Stage4AboveTwoFinalTrial_alpha_row
import Theorems.hex_39.hex_77.Thm_V7_Stage4AboveTwoFinalTrial_coeffB_zero
import Theorems.hex_5e.hex_23.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_zero
import Theorems.hex_dd.hex_45.Thm_V7_Stage4AboveTwoFinalTrial_coefficient_assumptions
import Theorems.hex_c6.hex_70.Thm_V7_Stage4AboveTwoFinalTrial_increment_at
import Theorems.hex_11.hex_4f.Thm_V7_Stage4AboveTwoFinalTrial_increment_of_lt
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
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.alpha_row
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffB_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffC_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_of_lt


attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualQ_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualR_zero

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eta : ℝ) (n : ℕ) (hp : 2 < p)
    (heta : 0 < eta) (hn : 1 ≤ n) (oracle : PairOracle d) :
    AboveDualPhaseDynamics (dualData p eta n oracle) := by
  refine ⟨hn, coefficient_assumptions p eta n hp heta hn, ?_, ?_⟩
  · change dualR p eta n oracle 0 =
      -(coeffB p eta n n n) • oracle.gradient (dualQ p eta n oracle 0)
    rw [dualR_zero, dualQ_zero]
  · intro k hk
    constructor
    · change dualQ p eta n oracle (k + 1) = dualQ p eta n oracle k -
        weightedSum (k + 1)
          (fun i => alpha p eta n (n - i) (n - 1 - k))
          (fun i => aboveMirrorMap p (dualR p eta n oracle i))
      rw [dualQ_succ, antiDiagonal_alpha p eta n k hk]
    · exact dualR_succ p eta n k oracle
end V7.Stage4AboveTwoFinalTrial
