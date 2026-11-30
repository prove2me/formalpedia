-- Prove2me | solution 1 for Auto.constantIncreaseDataReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:57:55.027718+00:00
-- url     : https://prove2.me/submissions/749b4aa6-5d6a-414c-9345-ea096fea4022

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_7b.hex_cb.Thm_Auto_aux_rhoKernelsReduction_lt_numeric
public import Theorems.hex_b5.hex_f9.Thm_Auto_aux_reduction_Crho_nonneg
public import Theorems.hex_9d.hex_b0.Thm_Auto_aux_C_inductPositiveTermsTheorem_pos
public import Theorems.hex_2a.hex_45.Thm_Auto_constantInductPositiveTermsTheorem


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    C_increaseDataReduction < (31 / 32 : ℝ) * (2 : ℝ) ^ (477 : ℕ) := by
  have hexp : Real.exp Real.pi < (56 : ℝ) := by
    have hlarge : Real.exp (3 : ℝ) < 27 := by
      calc
        Real.exp (3 : ℝ) = (Real.exp 1) ^ (3 : ℕ) := by
          rw [← Real.exp_nat_mul]
          norm_num
        _ < (3 : ℝ) ^ (3 : ℕ) := by
          exact pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_nonneg _) (by norm_num)
        _ = 27 := by norm_num
    have hsmall : Real.exp (3 / 20 : ℝ) < 6 / 5 := by
      apply (pow_lt_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num)
        (by norm_num : (20 : ℕ) ≠ 0)).mp
      calc
        Real.exp (3 / 20 : ℝ) ^ (20 : ℕ) = Real.exp (3 : ℝ) := by
          rw [← Real.exp_nat_mul]
          norm_num
        _ < 27 := hlarge
        _ < (6 / 5 : ℝ) ^ (20 : ℕ) := by norm_num
    have hpi : Real.pi < (3 : ℝ) + 3 / 20 := by
      calc
        Real.pi < 3.15 := Real.pi_lt_d2
        _ = (3 : ℝ) + 3 / 20 := by norm_num
    calc
      Real.exp Real.pi < Real.exp ((3 : ℝ) + 3 / 20) := Real.exp_lt_exp.mpr hpi
      _ = Real.exp (3 : ℝ) * Real.exp (3 / 20 : ℝ) := Real.exp_add _ _
      _ < (27 : ℝ) * (6 / 5 : ℝ) := by gcongr
      _ < 56 := by norm_num
  have hCG : C_gaussianDomination ^ (2 : ℕ) < (56 : ℝ) ^ (2 : ℕ) := by
    calc
      C_gaussianDomination ^ (2 : ℕ) = Real.exp Real.pi * Real.exp Real.pi := by
        rw [C_gaussianDomination, pow_two]
      _ < (56 : ℝ) * 56 := mul_self_lt_mul_self (Real.exp_nonneg _) hexp
      _ = (56 : ℝ) ^ (2 : ℕ) := by norm_num
  have hrho : C_rhoKernelsReduction < (44114430494276321280 : ℝ) :=
    aux_rhoKernelsReduction_lt_numeric
  have hCinduct := constantInductPositiveTermsTheorem
  have hCinductnonneg : 0 ≤ C_inductPositiveTermsTheorem :=
    aux_C_inductPositiveTermsTheorem_pos.le
  have hCGnonneg : 0 ≤ C_gaussianDomination ^ (2 : ℕ) := sq_nonneg _
  have hrhononneg : 0 ≤ C_rhoKernelsReduction := aux_reduction_Crho_nonneg
  unfold C_increaseDataReduction C_increaseDataGaussianExpansion
    C_increaseDataBracketDomination C_increaseDataBracketDominationCard
  have hnumeric : (56 : ℝ) ^ (2 : ℕ) * (44114430494276321280 : ℝ) <
      (31 : ℝ) * (2 : ℝ) ^ (72 : ℕ) := by
    norm_num
  have hpower :
      (2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ (359 : ℕ) * (2 : ℝ) ^ (3 : ℕ) *
        (2 : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (6 : ℕ) = (2 : ℝ) ^ (400 : ℕ) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have hleft :
      (2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ (359 : ℕ) *
          ((2 : ℝ) ^ (3 : ℕ) * (56 : ℝ) ^ (2 : ℕ) *
            ((2 : ℝ) ^ (10 : ℕ) * (44114430494276321280 : ℝ))) *
          ((2 ^ 6 : ℕ) : ℝ) =
        (2 : ℝ) ^ (400 : ℕ) *
          ((56 : ℝ) ^ (2 : ℕ) * (44114430494276321280 : ℝ)) := by
    rw [show ((2 ^ 6 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num]
    calc
      (2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ (359 : ℕ) *
          ((2 : ℝ) ^ (3 : ℕ) * (56 : ℝ) ^ (2 : ℕ) *
            ((2 : ℝ) ^ (10 : ℕ) * (44114430494276321280 : ℝ))) *
          (2 : ℝ) ^ (6 : ℕ) =
        ((2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ (359 : ℕ) * (2 : ℝ) ^ (3 : ℕ) *
          (2 : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (6 : ℕ)) *
          ((56 : ℝ) ^ (2 : ℕ) * (44114430494276321280 : ℝ)) := by ac_rfl
      _ = _ := by rw [hpower]
  have hdiv : (2 : ℝ) ^ (477 : ℕ) / 32 = (2 : ℝ) ^ (472 : ℕ) := by
    apply (div_eq_iff (by norm_num : (32 : ℝ) ≠ 0)).mpr
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← pow_add]
  have hpow472 : (2 : ℝ) ^ (400 : ℕ) * (2 : ℝ) ^ (72 : ℕ) =
      (2 : ℝ) ^ (472 : ℕ) := by
    rw [← pow_add]
  have hright : (31 / 32 : ℝ) * (2 : ℝ) ^ (477 : ℕ) =
      (2 : ℝ) ^ (400 : ℕ) * ((31 : ℝ) * (2 : ℝ) ^ (72 : ℕ)) := by
    calc
      (31 / 32 : ℝ) * (2 : ℝ) ^ (477 : ℕ) =
          31 * ((2 : ℝ) ^ (477 : ℕ) / 32) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ = 31 * (2 : ℝ) ^ (472 : ℕ) := by rw [hdiv]
      _ = 31 * ((2 : ℝ) ^ (400 : ℕ) * (2 : ℝ) ^ (72 : ℕ)) := by rw [hpow472]
      _ = (2 : ℝ) ^ (400 : ℕ) * ((31 : ℝ) * (2 : ℝ) ^ (72 : ℕ)) := by ac_rfl
  calc
    (2 : ℝ) ^ (22 : ℕ) * C_inductPositiveTermsTheorem *
        ((2 : ℝ) ^ (3 : ℕ) * C_gaussianDomination ^ (2 : ℕ) *
          ((2 : ℝ) ^ (10 : ℕ) * C_rhoKernelsReduction)) * ((2 ^ 6 : ℕ) : ℝ) <
      (2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ (359 : ℕ) *
        ((2 : ℝ) ^ (3 : ℕ) * (56 : ℝ) ^ (2 : ℕ) *
          ((2 : ℝ) ^ (10 : ℕ) * (44114430494276321280 : ℝ))) *
        ((2 ^ 6 : ℕ) : ℝ) := by
        gcongr
    _ < (31 / 32 : ℝ) * (2 : ℝ) ^ (477 : ℕ) := by
      rw [hleft, hright]
      exact mul_lt_mul_of_pos_left hnumeric (by positivity)
end Auto
