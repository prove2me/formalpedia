-- Prove2me | solution 1 for Auto.aux_standardBump_abs_le_threeHalves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:33:07.906505+00:00
-- url     : https://prove2.me/submissions/c5935d9f-e84a-4353-9ca0-40fe7d9c1a19

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9b.hex_d9.Thm_Auto_aux_intervalIndicatorFourier_eq_two_mul_sinc
public import Theorems.hex_b4.hex_a8.Thm_Auto_aux_standardBumpFinite_eq_sincProduct
public import Theorems.hex_ed.hex_e5.Thm_Auto_aux_standardBumpFinite_tendsto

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
    |standardBump x| ≤ 3 / 2 := by
  have hfinite (l : ℕ) : |standardBumpFinite l x| ≤ 3 / 2 := by
    rw [aux_standardBumpFinite_eq_sincProduct, abs_mul, Finset.abs_prod]
    have hbase : |aux_intervalIndicatorFourier (3 / 4) x| ≤ 3 / 2 := by
      rw [aux_intervalIndicatorFourier_eq_two_mul_sinc]
      calc
        |2 * (3 / 4) * Real.sinc (2 * Real.pi * (3 / 4) * x)| =
            (3 / 2) * |Real.sinc (2 * Real.pi * (3 / 4) * x)| := by
          rw [abs_mul, abs_mul]
          norm_num
        _ ≤ (3 / 2) * 1 := by
          gcongr
          exact Real.abs_sinc_le_one _
        _ = 3 / 2 := by ring
    have hprod : ∏ i ∈ Finset.range l,
        |Real.sinc (Real.pi / 4 * x * (2 : ℝ)⁻¹ ^ i)| ≤ 1 := by
      apply Finset.prod_le_one
      · intro i hi
        exact abs_nonneg _
      · intro i hi
        exact Real.abs_sinc_le_one _
    have hprodNonneg : 0 ≤ ∏ i ∈ Finset.range l,
        |Real.sinc (Real.pi / 4 * x * (2 : ℝ)⁻¹ ^ i)| := by
      apply Finset.prod_nonneg
      intro i hi
      exact abs_nonneg _
    calc
      |aux_intervalIndicatorFourier (3 / 4) x| *
          ∏ i ∈ Finset.range l, |Real.sinc (Real.pi / 4 * x * 2⁻¹ ^ i)| ≤
          (3 / 2) * 1 := mul_le_mul hbase hprod hprodNonneg (by norm_num)
      _ = 3 / 2 := by ring
  have habs : Tendsto (fun l : ℕ => |standardBumpFinite l x|)
      atTop (nhds |standardBump x|) := by
    simpa only [Real.norm_eq_abs] using (aux_standardBumpFinite_tendsto x).norm
  exact le_of_tendsto' habs hfinite
end Auto
