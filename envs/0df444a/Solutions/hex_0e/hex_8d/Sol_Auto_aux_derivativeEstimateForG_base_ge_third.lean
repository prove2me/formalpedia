-- Prove2me | solution 1 for Auto.aux_derivativeEstimateForG_base_ge_third
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:41:43.256388+00:00
-- url     : https://prove2.me/submissions/cf2b9d38-403f-4e3f-a873-74048980f7c3

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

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
    (1 / 3 : ℝ) ≤ 1 - Real.exp (-3 * Real.pi / 16) := by
  have hExpLower : (25 / 16 : ℝ) ≤ Real.exp (9 / 16 : ℝ) := by
    nlinarith [Real.add_one_le_exp (9 / 16 : ℝ)]
  have hInv : (Real.exp (9 / 16 : ℝ))⁻¹ ≤ (16 / 25 : ℝ) := by
    calc
      (Real.exp (9 / 16 : ℝ))⁻¹ ≤ (25 / 16 : ℝ)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hExpLower
      _ = 16 / 25 := by norm_num
  have hExp : Real.exp (-3 * Real.pi / 16) ≤ (16 / 25 : ℝ) := by
    calc
      Real.exp (-3 * Real.pi / 16) ≤ Real.exp (-(9 / 16 : ℝ)) := by
        apply (Real.exp_le_exp).mpr
        nlinarith [Real.pi_gt_three]
      _ = (Real.exp (9 / 16 : ℝ))⁻¹ := by rw [← Real.exp_neg]
      _ ≤ 16 / 25 := hInv
  linarith
end Auto
