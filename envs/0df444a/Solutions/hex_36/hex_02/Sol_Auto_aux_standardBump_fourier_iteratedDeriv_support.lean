-- Prove2me | solution 1 for Auto.aux_standardBump_fourier_iteratedDeriv_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:10:49.501333+00:00
-- url     : https://prove2.me/submissions/ef1b4121-7d8d-4039-afda-c6a650a8de77

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4f.hex_9f.Thm_Auto_aux_fourier_standardBump_support
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    tsupport (iteratedDeriv n
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))) ⊆
      Set.Icc (-1 : ℝ) 1 := by
  apply aux_tsupport_iteratedDeriv_subset _ n |>.trans
  exact closure_minimal aux_fourier_standardBump_support isClosed_Icc
end Auto
