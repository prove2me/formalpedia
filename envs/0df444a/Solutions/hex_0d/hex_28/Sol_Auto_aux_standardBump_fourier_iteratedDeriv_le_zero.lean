-- Prove2me | solution 1 for Auto.aux_standardBump_fourier_iteratedDeriv_le_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:13:29.261455+00:00
-- url     : https://prove2.me/submissions/f7169245-13e3-472b-a2f2-ec18aacfc9f0

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_17.hex_4a.Thm_Auto_standardBumpProperties_fourierShape

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (xi : ℝ) :
    ‖iteratedDeriv 0 (FourierTransform.fourier
      (fun x : ℝ => (standardBump x : ℂ))) xi‖ ≤ (2 : ℝ) ^ 0 := by
  obtain ⟨r, hr, hfourier⟩ := (standardBumpProperties_fourierShape).1 xi
  rw [iteratedDeriv_zero, hfourier, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr.1]
  norm_num
  exact hr.2
end Auto
