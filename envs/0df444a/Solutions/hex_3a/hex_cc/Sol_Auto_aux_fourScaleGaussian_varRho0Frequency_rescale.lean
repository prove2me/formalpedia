-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_varRho0Frequency_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:11:46.355379+00:00
-- url     : https://prove2.me/submissions/f53910d9-c917-4fe8-9144-3d7d1586f473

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
theorem _root_.solution (phiHat : ℝ → ℂ)
    (muMinus lambdaMinus nu : ℝ) (hlambdaMinus : lambdaMinus ≠ 0) :
    (fun xi : ℝ => gaussianBumpQuotient
      (muMinus * Real.sqrt |nu| / lambdaMinus) phiHat (lambdaMinus * xi)) =
      fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu := by
  funext xi
  have harg :
      (muMinus * Real.sqrt |nu| / lambdaMinus) * (lambdaMinus * xi) =
        muMinus * Real.sqrt |nu| * xi := by
    field_simp
  simp only [gaussianBumpQuotient, fourScaleGaussianVarRho0Frequency]
  rw [harg]
  simp
end Auto
