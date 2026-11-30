-- Prove2me | solution 1 for Auto.aux_integral_scaledBracketBumpReal_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:09:44.44815+00:00
-- url     : https://prove2.me/submissions/1bc8c7bf-dff0-4a46-b77a-fd0a033ad60a

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_84.hex_21.Thm_Auto_aux_twoBump_baseIntegral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n s a : ℝ) (hn : 1 < n) (hs : 0 < s) :
    ∫ x : ℝ, scaledBracketBumpReal n s (a - x) = 2 / (n - 1) := by
  rw [integral_sub_left_eq_self (fun x : ℝ => scaledBracketBumpReal n s x) volume a]
  unfold scaledBracketBumpReal
  rw [integral_const_mul]
  change s⁻¹ * (∫ a : ℝ, (1 + |s⁻¹ * a|) ^ (-n)) = _
  have hscale := MeasureTheory.Measure.integral_comp_inv_mul_left
    (fun y : ℝ => (1 + |y|) ^ (-n)) s
  rw [hscale]
  rw [smul_eq_mul, abs_of_pos hs, aux_twoBump_baseIntegral n hn]
  field_simp
end Auto
