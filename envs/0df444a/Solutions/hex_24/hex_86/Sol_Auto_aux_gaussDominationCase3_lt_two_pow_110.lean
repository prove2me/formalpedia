-- Prove2me | solution 1 for Auto.aux_gaussDominationCase3_lt_two_pow_110
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:53:22.618538+00:00
-- url     : https://prove2.me/submissions/85d18e02-ffa2-4517-aca2-404c0c6feb1a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_20.hex_2b.Thm_Auto_aux_C_hKernelEstimateGaussianDomination_nonneg
public import Theorems.hex_85.hex_54.Thm_Auto_constantHKernelEstimateGaussianDomination
public import Theorems.hex_a5.hex_7c.Thm_Auto_aux_C_fourScaleGaussianKernel_two_lt_value
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_b0.hex_a3.Thm_Auto_aux_exp_pi_lt_81
public import Theorems.hex_22.hex_40.Thm_Auto_aux_twoBumpEstimate_two_two


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    C_gaussDominationCase3 < (2 : ℝ) ^ (110 : ℕ) := by
  have hexp : Real.exp (2 * Real.pi) < 6656 := by
    calc
      Real.exp (2 * Real.pi) = (Real.exp Real.pi) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      _ < (81 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ aux_exp_pi_lt_81 (Real.exp_pos _).le (by norm_num)
      _ = 6561 := by norm_num
      _ < 6656 := by norm_num
  have hstd : C_standardBumpPropertiesTilde 0 2 = (2 : ℝ) ^ (18 : ℕ) := by
    norm_num [C_standardBumpPropertiesTilde]
  have hfour : C_fourScaleGaussianKernel 2 < 637436354528 :=
    aux_C_fourScaleGaussianKernel_two_lt_value
  have hfour0 : 0 ≤ C_fourScaleGaussianKernel 2 := by
    have hgauss : 0 ≤ max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate 2) :=
      (aux_C_gaussianBumpEstimate_nonneg 0).trans (le_max_left _ _)
    have hsecond : 0 ≤ max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate 2) :=
      (aux_C_secondGaussianEstimate_nonneg 0).trans (le_max_left _ _)
    unfold C_fourScaleGaussianKernel C_smoothDecay2
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hgauss)
      (mul_nonneg (by positivity) hsecond)
  have hH : C_hKernelEstimateGaussianDomination < (2 : ℝ) ^ (27 : ℕ) :=
    constantHKernelEstimateGaussianDomination.2
  have hH0 : 0 ≤ C_hKernelEstimateGaussianDomination :=
    aux_C_hKernelEstimateGaussianDomination_nonneg
  have htriangle : C_bumpTriangle 1 1 2 2 = 4 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde, Real.rpow_natCast]
  have htwo : C_twoBumpEstimate 2 2 = 16 := aux_twoBumpEstimate_two_two
  rw [C_gaussDominationCase3, hstd, htriangle, htwo]
  calc
    (2 : ℝ) ^ (7 : ℕ) * Real.exp (2 * Real.pi) * (2 : ℝ) ^ (18 : ℕ) *
        C_fourScaleGaussianKernel 2 * C_hKernelEstimateGaussianDomination * 4 * 16 <
      (2 : ℝ) ^ (7 : ℕ) * 6656 * (2 : ℝ) ^ (18 : ℕ) *
        637436354528 * (2 : ℝ) ^ (27 : ℕ) * 4 * 16 := by
      gcongr
    _ < (2 : ℝ) ^ (110 : ℕ) := by norm_num
end Auto
