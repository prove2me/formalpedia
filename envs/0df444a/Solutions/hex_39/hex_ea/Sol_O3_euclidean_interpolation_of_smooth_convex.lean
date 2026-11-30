-- Prove2me | solution 1 for O3.euclidean_interpolation_of_smooth_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:09.357183+00:00
-- url     : https://prove2.me/submissions/c6509eaa-ee6c-4069-93cd-a6c65d1e6ae5

import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
import Theorems.hex_f9.hex_5a.Thm_O3_Stage3Anchor_smooth_descent_lp
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
import Theorems.hex_78.hex_d5.Thm_O3_ogmgExecutionTrace_length
import Theorems.hex_34.hex_a7.Thm_O3_ogmgFunctionValue_zero
import Theorems.hex_bc.hex_d5.Thm_O3_ogmgGradient_eq
import Theorems.hex_ba.hex_f5.Thm_O3_ogmgInterpolationCheck_kind
import Theorems.hex_69.hex_c2.Thm_O3_ogmgObservation_gradient
import Theorems.hex_af.hex_93.Thm_O3_ogmgObservation_point
import Theorems.hex_06.hex_c6.Thm_O3_ogmgObservation_value
import Theorems.hex_27.hex_fa.Thm_O3_ogmgPairTerm_self
import Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
import Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
import Theorems.hex_69.hex_da.Thm_O3_ogmgState_zero_previousV
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_fc.hex_10.Thm_O3_pairing_self_eq_lpNorm_two_sq
import Theorems.hex_18.hex_76.Thm_O3_pairing_sub_left
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanA_succ
attribute [local simp] O3.euclideanA_zero
attribute [local simp] O3.euclideanEstimateState_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.ogmgAllInterpolationChecks_length
attribute [local simp] O3.ogmgExecutionTrace_length
attribute [local simp] O3.ogmgFunctionValue_zero
attribute [local simp] O3.ogmgGradient_eq
attribute [local simp] O3.ogmgInterpolationCheck_kind
attribute [local simp] O3.ogmgObservation_gradient
attribute [local simp] O3.ogmgObservation_point
attribute [local simp] O3.ogmgObservation_value
attribute [local simp] O3.ogmgPairTerm_self
attribute [local simp] O3.ogmgState_succ_previousV
attribute [local simp] O3.ogmgState_zero_current
attribute [local simp] O3.ogmgState_zero_previousV
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9ExecutionConfig_horizon
attribute [local simp] O3.stage9ExecutionConfig_theta
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9P_succ
attribute [local simp] O3.stage9P_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution
    {d : ℕ} (P : AdmissibleInstance d 2) (x y : Vec d) :
    (lpNorm 2 (P.grad x - P.grad y)) ^ (2 : ℕ) / (2 * P.L) ≤
      P.f x - P.f y - pairing (P.grad y) (x - y) := by
  let gx := P.grad x
  let gy := P.grad y
  let gd := gx - gy
  let z := x - P.L⁻¹ • gd
  let N := (lpNorm 2 gd) ^ (2 : ℕ)
  have hL : 0 < P.L := P.L_pos
  have hLne : P.L ≠ 0 := hL.ne'
  have hdes := Stage3Anchor.smooth_descent_lp P.p_gt_one
    (holderConjugate_conjugateExponent P.p_gt_one)
    P.gradient_spec P.smooth x z
  have hconv := Stage3Anchor.firstOrderConvex_of_coordinateGradient
    P.convex P.gradient_spec y z
  have hzsub : z - x = (-P.L⁻¹) • gd := by
    funext i
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hzy : z - y = (x - y) - P.L⁻¹ • gd := by
    funext i
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hnorm : (lpNorm 2 (z - x)) ^ (2 : ℕ) = P.L⁻¹ ^ 2 * N := by
    rw [hzsub, Stage2RouteC.lpNorm_smul (by norm_num)]
    rw [abs_neg, abs_of_pos (inv_pos.mpr hL)]
    dsimp only [N]
    ring
  have hpairx : pairing gx (z - x) = -P.L⁻¹ * pairing gx gd := by
    rw [hzsub, Stage2RouteD.pairing_smul_right]
  have hpairy : pairing gy (z - y) =
      pairing gy (x - y) - P.L⁻¹ * pairing gy gd := by
    rw [hzy]
    unfold pairing
    calc
      (∑ i, gy i * ((x - y) - P.L⁻¹ • gd) i) =
          ∑ i, (gy i * (x - y) i - P.L⁻¹ * (gy i * gd i)) := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hcross : pairing gx gd - pairing gy gd = N := by
    have hs : pairing gd gd = N := by
      exact pairing_self_eq_lpNorm_two_sq gd
    rw [show pairing gd gd = pairing gx gd - pairing gy gd by
      exact pairing_sub_left gx gy gd] at hs
    exact hs
  have hdes' : P.f z ≤ P.f x - P.L⁻¹ * pairing gx gd +
      (P.L / 2) * (P.L⁻¹ ^ 2 * N) := by
    change P.f z ≤ P.f x + pairing gx (z - x) +
      (P.L / 2) * (lpNorm 2 (z - x)) ^ (2 : ℕ) at hdes
    rw [hpairx, hnorm] at hdes
    linarith
  have hconv' : P.f y + pairing gy (x - y) -
      P.L⁻¹ * pairing gy gd ≤ P.f z := by
    change P.f y + pairing gy (z - y) ≤ P.f z at hconv
    rw [hpairy] at hconv
    linarith
  have hinvSq : P.L * (P.L⁻¹ ^ 2) = P.L⁻¹ := by
    field_simp [hLne]
  have hinvSqN : P.L * (P.L⁻¹ ^ 2) * N = P.L⁻¹ * N := by
    rw [hinvSq]
  have hquad : (P.L / 2) * (P.L⁻¹ ^ 2 * N) = P.L⁻¹ * N / 2 := by
    nlinarith [hinvSqN]
  rw [hquad] at hdes'
  have hcrossInv : P.L⁻¹ * (pairing gx gd - pairing gy gd) =
      P.L⁻¹ * N := by rw [hcross]
  change N / (2 * P.L) ≤ _
  have hhalf : P.L⁻¹ * N / 2 ≤
      P.f x - P.f y - pairing gy (x - y) := by
    nlinarith [hdes', hconv', hcrossInv]
  have heq : N / (2 * P.L) = P.L⁻¹ * N / 2 := by
    field_simp [hLne]
  rw [heq]
  exact hhalf
end O3
