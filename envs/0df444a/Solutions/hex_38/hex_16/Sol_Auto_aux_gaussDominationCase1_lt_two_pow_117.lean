-- Prove2me | solution 1 for Auto.aux_gaussDominationCase1_lt_two_pow_117
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:53:29.079364+00:00
-- url     : https://prove2.me/submissions/a17f8362-40d6-4cac-895b-8b381d30e0ac

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_20.hex_2b.Thm_Auto_aux_C_hKernelEstimateGaussianDomination_nonneg
public import Theorems.hex_85.hex_54.Thm_Auto_constantHKernelEstimateGaussianDomination
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_da.hex_1e.Thm_Auto_aux_C_meanFourScaleGaussianKernel_two_lt_value
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    C_gaussDominationCase1 < (2 : ℝ) ^ (117 : ℕ) := by
  have hexpPi : Real.exp Real.pi < 55 := by
    calc
      Real.exp Real.pi < Real.exp 4 := (Real.exp_lt_exp).mpr Real.pi_lt_four
      _ = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      _ < (2.7182818286 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
      _ < 55 := by norm_num
  have hexp : Real.exp (2 * Real.pi) < 3025 := by
    calc
      Real.exp (2 * Real.pi) = (Real.exp Real.pi) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      _ < (55 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hexpPi (Real.exp_pos _).le (by norm_num)
      _ = 3025 := by norm_num
  have hstd : C_standardBumpPropertiesTilde 0 2 = (2 : ℝ) ^ (18 : ℕ) := by
    norm_num [C_standardBumpPropertiesTilde]
  have hmean : C_meanFourScaleGaussianKernel 2 < 20397963318112 :=
    aux_C_meanFourScaleGaussianKernel_two_lt_value
  have hmean0 : 0 ≤ C_meanFourScaleGaussianKernel 2 := by
    have hK : 0 ≤ C_meanValueBumpEstimate 2 := by
      unfold C_meanValueBumpEstimate
      positivity
    have hM : 0 ≤ aux_maxUpTo C_gaussianBumpEstimate 2 :=
      (aux_C_gaussianBumpEstimate_nonneg 0).trans
        (aux_le_maxUpTo C_gaussianBumpEstimate (Nat.zero_le _))
    have hT : 0 ≤ aux_maxUpTo
        (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) 2 := by
      have hzero : 0 ≤ (2 : ℝ) ^ 0 * C_secondGaussianEstimate 0 := by
        simpa using aux_C_secondGaussianEstimate_nonneg 0
      exact hzero.trans (aux_le_maxUpTo
        (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) (Nat.zero_le _))
    unfold C_meanFourScaleGaussianKernel
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hK) hM)
      (mul_nonneg (mul_nonneg (by norm_num) hK) hT)
  have hH_eq : C_hKernelEstimateGaussianDomination = 51 ^ 2 * 2 ^ 15 + 12 ^ 2 :=
    constantHKernelEstimateGaussianDomination.1
  have hH0 : 0 ≤ C_hKernelEstimateGaussianDomination :=
    aux_C_hKernelEstimateGaussianDomination_nonneg
  have htwoeq : C_twoBumpEstimate (3 / 2) (3 / 2) = 12 * Real.sqrt 2 := by
    norm_num [C_twoBumpEstimate, Real.rpow_natCast, Real.sqrt_eq_rpow]
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.sqrt_eq_rpow]
    norm_num
    ring
  have hsqrt2 : Real.sqrt (2 : ℝ) < 17 / 12 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have htwo : C_twoBumpEstimate (3 / 2) (3 / 2) < 17 := by
    rw [htwoeq]
    nlinarith
  have hbump : C_bumpTriangle (-(1 / 2)) (1 / 2) (3 / 2) (3 / 2) = 1 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde]
  have hmax : max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
      (4 * C_bumpTriangle (-(1 / 2)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2)) < 68 := by
    rw [hbump]
    apply max_lt
    · nlinarith
    · nlinarith
  have hmax0 : 0 ≤ max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
      (4 * C_bumpTriangle (-(1 / 2)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2)) := by
    rw [hbump, htwoeq]
    positivity
  rw [C_gaussDominationCase1, hstd, hH_eq]
  calc
    2 * ((2 : ℝ) ^ (7 : ℕ) * Real.pi * Real.exp (2 * Real.pi) * (2 : ℝ) ^ (18 : ℕ) *
        C_meanFourScaleGaussianKernel 2 * (51 ^ 2 * 2 ^ 15 + 12 ^ 2) *
        max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
          (4 * C_bumpTriangle (-(1 / 2)) (1 / 2) (3 / 2) (3 / 2) *
            C_twoBumpEstimate (3 / 2) (3 / 2))) <
      2 * ((2 : ℝ) ^ (7 : ℕ) * 4 * 3025 * (2 : ℝ) ^ (18 : ℕ) *
        20397963318112 * (51 ^ 2 * 2 ^ 15 + 12 ^ 2) * 68) := by
      gcongr
      exact Real.pi_lt_four
    _ < (2 : ℝ) ^ (117 : ℕ) := by norm_num
end Auto
