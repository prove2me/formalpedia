-- Prove2me | solution 1 for Auto.aux_standardBump_weighted_abs_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:04:59.070014+00:00
-- url     : https://prove2.me/submissions/8015c4de-692e-42d6-b996-0da40b0ee499

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_13.hex_57.Thm_Auto_aux_standardBump_abs_le_fourInverse
public import Theorems.hex_2c.hex_ee.Thm_Auto_aux_standardBump_abs_le_threeHalves

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    |x| ^ 2 * |standardBump x| ≤ 16 * (1 + x ^ 2)⁻¹ := by
  by_cases hx : |x| ≤ 1
  · have hbound := aux_standardBump_abs_le_threeHalves x
    have hxPow : |x| ^ 2 ≤ 1 := by
      exact pow_le_one₀ (abs_nonneg x) hx
    have hweight : |x| ^ 2 * |standardBump x| ≤ 3 / 2 := by
      calc
        |x| ^ 2 * |standardBump x| ≤ 1 * (3 / 2) :=
          mul_le_mul hxPow hbound (abs_nonneg _) (by norm_num)
        _ = 3 / 2 := by ring
    have hxSq : x ^ 2 ≤ 1 := by
      have h := (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1)).mpr hx
      simpa only [sq_abs, one_pow] using h
    have hden : 0 < 1 + x ^ 2 := by positivity
    rw [show 16 * (1 + x ^ 2)⁻¹ = 16 / (1 + x ^ 2) by rw [div_eq_mul_inv]]
    apply (le_div_iff₀ hden).2
    calc
      (|x| ^ 2 * |standardBump x|) * (1 + x ^ 2) ≤ (3 / 2) * 2 := by
        gcongr
        nlinarith
      _ ≤ 16 := by norm_num
  · have hx' : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have hxpos : 0 < |x| := lt_of_lt_of_le (by norm_num) hx'
    have hxne : x ≠ 0 := abs_ne_zero.mp (ne_of_gt hxpos)
    have hraw := aux_standardBump_abs_le_fourInverse x hxne
    have hpi4 : 64 < Real.pi ^ 4 := by
      have hfactor : 0 < (Real.pi - 3) *
          (Real.pi ^ 3 + 3 * Real.pi ^ 2 + 9 * Real.pi + 27) := by
        apply mul_pos
        · linarith [Real.pi_gt_three]
        · positivity
      nlinarith
    have hxSq : 1 ≤ x ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ hx'
    have hden : 0 < 1 + x ^ 2 := by positivity
    have hpoly : 512 * (1 + x ^ 2) ≤ x ^ 2 * (Real.pi ^ 4 * 16) := by
      calc
        512 * (1 + x ^ 2) ≤ 512 * (2 * x ^ 2) := by
          gcongr
          nlinarith
        _ = 1024 * x ^ 2 := by ring
        _ ≤ (16 * Real.pi ^ 4) * x ^ 2 := by
          gcongr
          nlinarith [hpi4]
        _ = x ^ 2 * (Real.pi ^ 4 * 16) := by ring
    have hcompare : |x| ^ 2 * (512 * (Real.pi * |x|)⁻¹ ^ 4) ≤
        16 / (1 + x ^ 2) := by
      apply (le_div_iff₀ hden).2
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hxpos]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hpoly
    calc
      |x| ^ 2 * |standardBump x| ≤ |x| ^ 2 *
          (512 * (Real.pi * |x|)⁻¹ ^ 4) :=
        mul_le_mul_of_nonneg_left hraw (pow_nonneg (abs_nonneg _) _)
      _ ≤ 16 / (1 + x ^ 2) := hcompare
      _ = 16 * (1 + x ^ 2)⁻¹ := by rw [div_eq_mul_inv]
end Auto
