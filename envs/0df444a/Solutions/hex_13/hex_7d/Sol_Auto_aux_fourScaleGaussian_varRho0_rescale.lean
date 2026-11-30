-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_varRho0_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:39:28.498906+00:00
-- url     : https://prove2.me/submissions/e3657bff-df78-4254-a8d1-6b38259cf462

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3a.hex_cc.Thm_Auto_aux_fourScaleGaussian_varRho0Frequency_rescale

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
    (muMinus lambdaMinus nu : ℝ) (hlambdaMinus : lambdaMinus ≠ 0) :
    fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu =
      FourierTransformInv.fourierInv (fun xi : ℝ => gaussianBumpQuotient
        (muMinus * Real.sqrt |nu| / lambdaMinus) phiHat (lambdaMinus * xi)) := by
  unfold fourScaleGaussianVarRho0
  rw [← aux_fourScaleGaussian_varRho0Frequency_rescale phiHat muMinus lambdaMinus nu hlambdaMinus]
end Auto
