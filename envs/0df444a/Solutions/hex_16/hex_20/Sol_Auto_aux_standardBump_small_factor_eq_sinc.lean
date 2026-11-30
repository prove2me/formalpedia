-- Prove2me | solution 1 for Auto.aux_standardBump_small_factor_eq_sinc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:13:59.006794+00:00
-- url     : https://prove2.me/submissions/c656621b-301b-44df-bfda-b12394e362a2

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9b.hex_d9.Thm_Auto_aux_intervalIndicatorFourier_eq_two_mul_sinc

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (i : ℕ) (x : ℝ) :
    (2 : ℝ) ^ (i + 2) *
        aux_intervalIndicatorFourier ((2 : ℝ) ^ (-(i : ℤ) - 3)) x =
      Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) := by
  rw [aux_intervalIndicatorFourier_eq_two_mul_sinc]
  have hpow : (2 : ℝ) ^ (-(i : ℤ) - 3) =
      (1 / 8 : ℝ) * ((2 : ℝ)⁻¹) ^ i := by
    rw [show (-(i : ℤ) - 3) = -((i : ℤ) + 3) by omega, zpow_neg]
    rw [zpow_add₀ (by norm_num)]
    norm_num
    rw [← inv_pow]
    norm_num
  rw [hpow]
  have hcoeff : (2 : ℝ) ^ (i + 2) *
      (2 * ((1 / 8 : ℝ) * ((2 : ℝ)⁻¹) ^ i)) = 1 := by
    rw [pow_add, pow_two]
    field_simp
    have htwo : (1 / 2 : ℝ) ^ i = ((2 : ℝ) ^ i)⁻¹ := by
      rw [← inv_pow]
      norm_num
    rw [htwo]
    field_simp
    norm_num
  have harg : 2 * Real.pi * ((1 / 8 : ℝ) * ((2 : ℝ)⁻¹) ^ i) * x =
      (Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i := by ring
  rw [harg]
  calc
    (2 : ℝ) ^ (i + 2) *
        (2 * ((1 / 8 : ℝ) * ((2 : ℝ)⁻¹) ^ i) *
          Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)) =
        ((2 : ℝ) ^ (i + 2) *
          (2 * ((1 / 8 : ℝ) * ((2 : ℝ)⁻¹) ^ i))) *
          Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) := by ring
    _ = Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) := by rw [hcoeff, one_mul]
end Auto
