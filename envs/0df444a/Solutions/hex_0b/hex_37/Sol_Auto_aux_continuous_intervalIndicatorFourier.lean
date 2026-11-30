-- Prove2me | solution 1 for Auto.aux_continuous_intervalIndicatorFourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:42:12.09131+00:00
-- url     : https://prove2.me/submissions/7141b857-d55f-4f23-9746-796e13ec2e54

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
theorem _root_.solution (r : ℝ) :
    Continuous (aux_intervalIndicatorFourier r) := by
  rw [show aux_intervalIndicatorFourier r =
      fun x : ℝ => 2 * r * Real.sinc (2 * Real.pi * r * x) by
    funext x
    exact aux_intervalIndicatorFourier_eq_two_mul_sinc r x]
  fun_prop
end Auto
