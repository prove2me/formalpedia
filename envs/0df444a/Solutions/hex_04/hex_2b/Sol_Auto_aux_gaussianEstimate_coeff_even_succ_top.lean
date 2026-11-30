-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_coeff_even_succ_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:27:50.433568+00:00
-- url     : https://prove2.me/submissions/6bbcbb71-e6cb-4fb1-82ea-407a9d3a5302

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
    aux_gaussianEstimate_coeff (2 * q + 2) (q + 1) =
      aux_gaussianEstimate_coeff (2 * q + 1) q := by
  have hsubL : 2 * q + 2 - 2 * (q + 1) = 0 := by omega
  have hsubR : 2 * q + 1 - 2 * q = 1 := by omega
  have hpowL : 2 * q + 2 - (q + 1) = q + 1 := by omega
  have hpowR : 2 * q + 1 - q = q + 1 := by omega
  have hqfac : (q + 1).factorial = (q + 1) * q.factorial := Nat.factorial_succ q
  have hnfact : (2 * q + 2).factorial =
      (2 * q + 2) * (2 * q + 1).factorial := by
    rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, Nat.factorial_succ]
  simp only [aux_gaussianEstimate_coeff]
  rw [hsubL, hsubR, hpowL, hpowR, hqfac, hnfact]
  push_cast
  field_simp
  ring
end Auto
