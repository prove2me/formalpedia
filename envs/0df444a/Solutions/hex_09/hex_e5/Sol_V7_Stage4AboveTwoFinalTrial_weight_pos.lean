-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.weight_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:25:03.096402+00:00
-- url     : https://prove2.me/submissions/f68ab008-3f7a-48e7-a0e9-87b91c9f4545

import Definitions.hex_a5.hex_b2.Def_V7_Proofs_Stage4AboveTwoDualPhase_AnalyticPrefix
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_2e.hex_03.Thm_V7_Stage4AboveTwoFinalTrial_gamma_pos
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_0f.hex_4f.Thm_V7_Stage4AboveTwo_gamma_pos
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


attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_at

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution {p eta : ℝ} {n k : ℕ} (hp : 2 < p)
    (heta : 0 < eta) (hn : 1 ≤ n) (hk : k ≤ n) :
    0 < weight p eta n k := by
  by_cases hlt : k < n
  · rw [weight_of_lt hlt]
    exact mul_pos (gamma_pos hp heta hn) (sq_pos_of_pos (by positivity))
  · have hkn : k = n := by omega
    subst k
    rw [weight_at]
    exact mul_pos (gamma_pos hp heta hn) (sq_pos_of_pos (by
      exact_mod_cast (Nat.zero_lt_of_lt hn)))
end V7.Stage4AboveTwoFinalTrial
