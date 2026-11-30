-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_coeff_even_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:27:47.711255+00:00
-- url     : https://prove2.me/submissions/c83696ee-5f40-4325-ad2f-64feb8fb876e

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
theorem _root_.solution (q : ℕ) :
    aux_gaussianEstimate_coeff (2 * q + 2) 0 =
      2 * Real.pi * aux_gaussianEstimate_coeff (2 * q + 1) 0 := by
  simp [aux_gaussianEstimate_coeff, Nat.factorial_succ]
  field_simp
  ring
end Auto
