-- Prove2me | solution 1 for Auto.aux_standardBump_abs_le_fourInverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:59:02.166158+00:00
-- url     : https://prove2.me/submissions/c679c7bf-f9cc-4e8a-a1f3-c60f54462ee7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b4.hex_a8.Thm_Auto_aux_standardBumpFinite_eq_sincProduct
public import Theorems.hex_ed.hex_e5.Thm_Auto_aux_standardBumpFinite_tendsto
public import Theorems.hex_5b.hex_e9.Thm_Auto_aux_standardBump_sinc_shifted_tail_abs_le_one
public import Theorems.hex_d2.hex_54.Thm_Auto_aux_standardBump_sinc_factor_abs_le_inverse
public import Theorems.hex_ca.hex_3a.Thm_Auto_aux_standardBump_base_abs_le_inverse

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) (hx : x ≠ 0) :
    |standardBump x| ≤ 512 * (Real.pi * |x|)⁻¹ ^ 4 := by
  have hfinite (l : ℕ) :
      |standardBumpFinite (3 + l) x| ≤ 512 * (Real.pi * |x|)⁻¹ ^ 4 := by
    rw [aux_standardBumpFinite_eq_sincProduct, Finset.prod_range_add]
    rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    let q : ℝ := (Real.pi * |x|)⁻¹
    have hq : 0 ≤ q := by
      dsimp [q]
      positivity
    have hbase : |aux_intervalIndicatorFourier (3 / 4) x| ≤ q := by
      simpa only [q] using aux_standardBump_base_abs_le_inverse x hx
    have hzero : |Real.sinc (Real.pi / 4 * x * (2 : ℝ)⁻¹ ^ 0)| ≤ 4 * q := by
      have h := aux_standardBump_sinc_factor_abs_le_inverse 0 x hx
      norm_num [q] at h ⊢
      exact h
    have hone : |Real.sinc (Real.pi / 4 * x * (2 : ℝ)⁻¹ ^ 1)| ≤ 8 * q := by
      have h := aux_standardBump_sinc_factor_abs_le_inverse 1 x hx
      norm_num [q] at h ⊢
      exact h
    have htwo : |Real.sinc (Real.pi / 4 * x * (2 : ℝ)⁻¹ ^ 2)| ≤ 16 * q := by
      have h := aux_standardBump_sinc_factor_abs_le_inverse 2 x hx
      norm_num [q] at h ⊢
      exact h
    have htail : ∏ i ∈ Finset.range l,
        |Real.sinc (Real.pi / 4 * x * (2 : ℝ)⁻¹ ^ (3 + i))| ≤ 1 :=
      aux_standardBump_sinc_shifted_tail_abs_le_one 3 l x
    calc
      |aux_intervalIndicatorFourier (3 / 4) x| *
          (1 * |Real.sinc (Real.pi / 4 * x * 2⁻¹ ^ 0)| *
            |Real.sinc (Real.pi / 4 * x * 2⁻¹ ^ 1)| *
            |Real.sinc (Real.pi / 4 * x * 2⁻¹ ^ 2)| *
            ∏ x_1 ∈ Finset.range l, |Real.sinc (Real.pi / 4 * x * 2⁻¹ ^ (3 + x_1))|) ≤
          q * (1 * (4 * q) * (8 * q) * (16 * q) * 1) := by
        gcongr
      _ = 512 * (Real.pi * |x|)⁻¹ ^ 4 := by
        dsimp [q]
        ring
  have hlim := (Filter.tendsto_add_atTop_iff_nat 3).2
    (aux_standardBumpFinite_tendsto x)
  have habs : Tendsto (fun l : ℕ => |standardBumpFinite (3 + l) x|)
      atTop (nhds |standardBump x|) := by
    simpa only [Real.norm_eq_abs, add_comm] using hlim.norm
  exact le_of_tendsto' habs hfinite
end Auto
