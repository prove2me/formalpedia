-- Prove2me | solution 1 for Auto.aux_standardBump_weighted_norm_integral_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:13:20.209668+00:00
-- url     : https://prove2.me/submissions/4ee5bd68-f383-46bc-8cc1-3baf809410bf

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d9.hex_57.Thm_Auto_aux_standardBump_weighted_norm_integrable
public import Theorems.hex_3f.hex_b1.Thm_Auto_aux_standardBump_weighted_abs_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    ∫ x : ℝ, |x| ^ 2 * ‖(standardBump x : ℂ)‖ ≤ 64 := by
  have hleft : Integrable (fun x : ℝ => |x| ^ 2 * ‖(standardBump x : ℂ)‖) :=
    aux_standardBump_weighted_norm_integrable 2
  have hright : Integrable (fun x : ℝ => 16 * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul 16
  calc
    ∫ x : ℝ, |x| ^ 2 * ‖(standardBump x : ℂ)‖ ≤
        ∫ x : ℝ, 16 * (1 + x ^ 2)⁻¹ :=
      integral_mono hleft hright (fun x => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using aux_standardBump_weighted_abs_two x)
    _ = 16 * Real.pi := by
      rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ 64 := by nlinarith [Real.pi_le_four]
end Auto
