-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_varRho1_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:40:03.354648+00:00
-- url     : https://prove2.me/submissions/79c01d63-f00b-4397-9036-a9dab49d1562

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d8.hex_74.Thm_Auto_aux_fourScaleGaussian_inverseFourier_neg
public import Theorems.hex_80.hex_8a.Thm_Auto_aux_fourScaleGaussian_varRho1Frequency_rescale

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (phiHat : ℝ → ℂ)
    (muMinus lambdaPlus nu : ℝ) (hlambdaPlus : lambdaPlus ≠ 0) :
    fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu =
      fun x : ℝ => -FourierTransformInv.fourierInv (fun xi : ℝ => gaussianBumpQuotient
        (muMinus * Real.sqrt |nu| / lambdaPlus) phiHat (lambdaPlus * xi)) x := by
  unfold fourScaleGaussianVarRho1
  rw [← aux_fourScaleGaussian_varRho1Frequency_rescale phiHat muMinus lambdaPlus nu hlambdaPlus]
  exact aux_fourScaleGaussian_inverseFourier_neg _
end Auto
