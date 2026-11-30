-- Prove2me | solution 1 for Auto.aux_rho_constant_dominates_mean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:37:55.475084+00:00
-- url     : https://prove2.me/submissions/8c31653c-8041-42a3-9c06-69c94f3ac56f

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_be.hex_36.Thm_Auto_aux_rho_cmean_nonneg
public import Theorems.hex_ac.hex_db.Thm_Auto_aux_rho_cfour_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    2 * Real.pi * ((2 : ℝ) ^ 18 * C_meanFourScaleGaussianKernel 2) ≤
      C_rhoKernelsReduction := by
  have hmean := aux_rho_cmean_nonneg 2
  have hfour := aux_rho_cfour_nonneg 2
  have hpi : 2 * Real.pi ≤ 8 := by nlinarith [Real.pi_lt_four]
  calc
    2 * Real.pi * ((2 : ℝ) ^ 18 * C_meanFourScaleGaussianKernel 2) ≤
        8 * ((2 : ℝ) ^ 18 * C_meanFourScaleGaussianKernel 2) :=
      mul_le_mul_of_nonneg_right hpi (mul_nonneg (by positivity) hmean)
    _ = (2 : ℝ) ^ 21 * C_meanFourScaleGaussianKernel 2 := by ring
    _ ≤ (2 : ℝ) ^ 21 *
        (C_meanFourScaleGaussianKernel 2 + C_fourScaleGaussianKernel 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hfour) (by positivity)
    _ = C_rhoKernelsReduction := rfl
end Auto
