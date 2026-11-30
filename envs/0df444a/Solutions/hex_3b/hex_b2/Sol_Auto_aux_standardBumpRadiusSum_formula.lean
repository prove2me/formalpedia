-- Prove2me | solution 1 for Auto.aux_standardBumpRadiusSum_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:29:55.546393+00:00
-- url     : https://prove2.me/submissions/c40ee7cb-cdbd-422d-9f9a-1cbea16a126f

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
theorem _root_.solution (n : ℕ) :
    aux_standardBumpRadiusSum n =
      1 / 4 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
  unfold aux_standardBumpRadiusSum
  simp only [aux_standardBumpRadius]
  rw [← Finset.mul_sum]
  have h := geom_sum_mul (1 / 2 : ℝ) n
  norm_num at h ⊢
  linarith
end Auto
