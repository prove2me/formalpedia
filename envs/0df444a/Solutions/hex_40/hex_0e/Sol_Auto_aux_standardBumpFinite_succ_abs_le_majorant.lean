-- Prove2me | solution 1 for Auto.aux_standardBumpFinite_succ_abs_le_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:39:07.017314+00:00
-- url     : https://prove2.me/submissions/9dff5ec0-6304-4092-a764-93733b4d6928

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b4.hex_a8.Thm_Auto_aux_standardBumpFinite_eq_sincProduct
public import Theorems.hex_d6.hex_0e.Thm_Auto_aux_standardBump_base_sinc_abs_le_majorant
public import Theorems.hex_69.hex_e1.Thm_Auto_aux_standardBump_first_sinc_abs_le_majorant
public import Theorems.hex_f4.hex_a1.Thm_Auto_aux_standardBump_sinc_tail_abs_le_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) :
    |standardBumpFinite (n + 1) x| ≤ 12 * (1 + x ^ 2)⁻¹ := by
  rw [aux_standardBumpFinite_eq_sincProduct, Finset.prod_range_succ']
  rw [abs_mul, abs_mul]
  have htail :
      |(∏ i ∈ Finset.range n,
        Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ (i + 1)))| ≤ 1 :=
    aux_standardBump_sinc_tail_abs_le_one n x
  have hfirst := aux_standardBump_first_sinc_abs_le_majorant x
  have htailFirst :
      abs (∏ i ∈ Finset.range n,
        Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ (i + 1))) *
          abs (Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ 0)) ≤
        1 * (4 * (1 + |x|)⁻¹) :=
    mul_le_mul htail hfirst (abs_nonneg _) (by positivity)
  have hbase := aux_standardBump_base_sinc_abs_le_majorant x
  have hden : 0 < 1 + |x| := by positivity
  have hdenSq : 0 < (1 + |x|) ^ 2 := sq_pos_of_pos hden
  have hcompare : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hinv : ((1 + |x|) ^ 2)⁻¹ ≤ (1 + x ^ 2)⁻¹ :=
    (inv_le_inv₀ hdenSq (by positivity)).2 hcompare
  calc
    abs (aux_intervalIndicatorFourier (3 / 4) x) *
        (abs (∏ i ∈ Finset.range n,
          Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ (i + 1))) *
          abs (Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ 0))) ≤
        (3 * (1 + |x|)⁻¹) * (1 * (4 * (1 + |x|)⁻¹)) :=
      mul_le_mul hbase htailFirst (by positivity) (by positivity)
    _ = 12 * ((1 + |x|) ^ 2)⁻¹ := by
      field_simp [ne_of_gt hden]
      ring
    _ ≤ 12 * (1 + x ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)
end Auto
