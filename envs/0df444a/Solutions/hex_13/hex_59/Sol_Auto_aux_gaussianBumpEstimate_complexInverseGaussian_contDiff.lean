-- Prove2me | solution 1 for Auto.aux_gaussianBumpEstimate_complexInverseGaussian_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:23.680956+00:00
-- url     : https://prove2.me/submissions/5a0ebb26-30d0-4ddc-b586-7880962e8d59

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_c0.hex_01.Thm_Auto_aux_gaussianBumpEstimate_inverseGaussian_contDiff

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
    ContDiff ℝ (n + 1) (fun x : ℝ => (((Auto.gaussian x)⁻¹ : ℝ) : ℂ)) := by
  simpa [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.contDiff.comp (aux_gaussianBumpEstimate_inverseGaussian_contDiff n)
end Auto
