-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.lpNorm_le_lpNorm_of_exponent_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:49:23.969136+00:00
-- url     : https://prove2.me/submissions/516b5714-73da-42fd-b83c-67ab34b40ef1

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_58.hex_a6.Thm_O3_Experimental_lpNorm_rpow_eq_lpPower
import Theorems.hex_77.hex_27.Thm_O3_Stage2RouteB_lpNorm_rpow_eq_lpPower
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_9c.hex_9f.Thm_O3_lpPower_nonneg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_92.hex_63.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_apply_le_lpNorm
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
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution {r p : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) {d : ℕ} (x : Point d) :
    lpNorm p x ≤ lpNorm r x := by
  have hp : 1 ≤ p := hr.trans hrp
  by_cases hx : x = 0
  · subst x
    simp [O3.lpNorm_zero (lt_of_lt_of_le zero_lt_one hp),
      O3.lpNorm_zero (lt_of_lt_of_le zero_lt_one hr)]
  · let A : ℝ := lpNorm r x
    let y : Point d := (1 / A) • x
    have hA : 0 < A := O3.lpNorm_pos_of_ne_zero hx
    have hyr : lpNorm r y = 1 := by
      change O3.lpNorm r ((1 / A) • x) = 1
      rw [O3.Stage2RouteC.lpNorm_smul hr, abs_of_pos (one_div_pos.mpr hA)]
      change (1 / A) * A = 1
      field_simp [hA.ne']
    have hpower : O3.lpPower p y ≤ O3.lpPower r y := by
      unfold O3.lpPower
      apply Finset.sum_le_sum
      intro i _
      have hcoord : |y i| ≤ 1 := by
        have hi := norm_apply_le_lpNorm hr y i
        simpa [Real.norm_eq_abs, hyr] using hi
      exact Real.rpow_le_rpow_of_exponent_ge'
        (abs_nonneg (y i)) hcoord (by linarith) hrp
    have hpowerOne : O3.lpPower p y ≤ 1 := by
      calc
        O3.lpPower p y ≤ O3.lpPower r y := hpower
        _ = lpNorm r y ^ r :=
          (O3.Experimental.lpNorm_rpow_eq_lpPower (by linarith : r ≠ 0) y).symm
        _ = 1 := by rw [hyr, Real.one_rpow]
    have hyp : lpNorm p y ≤ 1 := by
      unfold lpNorm O3.lpNorm
      exact Real.rpow_le_one (O3.lpPower_nonneg p y) hpowerOne
        (by positivity)
    have hxy : A • y = x := by
      change A • ((1 / A) • x) = x
      rw [← mul_smul]
      field_simp [hA.ne']
      simp
    calc
      lpNorm p x = lpNorm p (A • y) := congrArg (lpNorm p) hxy.symm
      _ = A * lpNorm p y := by
        change O3.lpNorm p (A • y) = A * O3.lpNorm p y
        rw [O3.Stage2RouteC.lpNorm_smul hp, abs_of_pos hA]
      _ ≤ A := by nlinarith
      _ = lpNorm r x := rfl
end V7.Stage5AboveTwoLowerResume
