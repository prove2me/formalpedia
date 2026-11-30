-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_inverseGaussianScaled_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:18:10.647136+00:00
-- url     : https://prove2.me/submissions/1458c1cc-1fae-40cd-b142-8d8cae688a62

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos
public import Theorems.hex_9c.hex_13.Thm_Auto_gaussian_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (a : ℝ) :
    Continuous (fun x : ℝ => (Auto.gaussian (a * x) : ℂ)⁻¹) := by
  have hbase : Continuous (fun x : ℝ => (Auto.gaussian (a * x) : ℂ)) :=
    Complex.continuous_ofReal.comp (gaussian_continuous.comp (by fun_prop))
  apply hbase.inv₀
  intro x
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (aux_gaussian_pos (a * x)))
end Auto
