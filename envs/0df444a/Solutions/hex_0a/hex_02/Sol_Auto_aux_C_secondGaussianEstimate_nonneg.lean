-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:23:34.791529+00:00
-- url     : https://prove2.me/submissions/285a048f-f793-4fad-9277-ff303d86df2e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_4d.hex_17.Thm_Auto_aux_C_faaDiBruno_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    0 ≤ C_secondGaussianEstimate N := by
  unfold C_secondGaussianEstimate
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro l _
  apply mul_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · exact Real.rpow_nonneg (by positivity) _
    · exact aux_C_gaussianBumpEstimate_nonneg l
  · exact aux_C_faaDiBruno_nonneg (N - l)
end Auto
