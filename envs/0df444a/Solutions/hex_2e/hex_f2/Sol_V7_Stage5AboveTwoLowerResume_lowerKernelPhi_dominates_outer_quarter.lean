-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.lowerKernelPhi_dominates_outer_quarter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:45:34.137346+00:00
-- url     : https://prove2.me/submissions/ce478ad5-26d3-4f41-9216-6bfde8b6e90b

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_2c.hex_67.Thm_V7_Stage5AboveTwoLowerResume_lpNorm_le_lpNorm_of_exponent_le
import Theorems.hex_50.hex_d1.Thm_V7_Stage5AboveTwoLowerResume_self_lt_two_mul_rpow_of_three_four_lt
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_ae.hex_18.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_eq_norm_power


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution {p r theta : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (htheta : 1 < theta)
    (hthetaUpper : theta < 5 / 4) {d : ℕ} (u : Point d)
    (huLower : 3 / 4 < lpNorm p u) (huUpper : lpNorm p u ≤ 1) :
    lpNorm p u < lowerKernelPhi r theta u := by
  rw [lowerKernelPhi_eq_norm_power (by linarith : r ≠ 0)]
  have hmono := lpNorm_le_lpNorm_of_exponent_le hr hrp u
  have hpow := Real.rpow_le_rpow (O3.lpNorm_nonneg p u) hmono
    (by linarith : 0 ≤ 2 * theta)
  have hscalar := self_lt_two_mul_rpow_of_three_four_lt huLower huUpper
    (by linarith : 0 ≤ 2 * theta) (by linarith : 2 * theta < 3)
  nlinarith
end V7.Stage5AboveTwoLowerResume
