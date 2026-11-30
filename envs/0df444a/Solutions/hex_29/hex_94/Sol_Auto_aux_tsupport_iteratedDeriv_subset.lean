-- Prove2me | solution 1 for Auto.aux_tsupport_iteratedDeriv_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:44:08.97244+00:00
-- url     : https://prove2.me/submissions/58365e0c-5181-4648-88ae-db622e06633d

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
theorem _root_.solution (zeta : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n zeta) ⊆ tsupport zeta := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using (Set.Subset.rfl : tsupport zeta ⊆ tsupport zeta)
  | succ n hn =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans hn
end Auto
