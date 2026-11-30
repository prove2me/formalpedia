-- Prove2me | solution 1 for Auto.aux_squareRootGaussianDifference_eq_diagonalSquareRoot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:22:30.604452+00:00
-- url     : https://prove2.me/submissions/c35ab37b-a38f-454e-8ab0-994263a599c7

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_5e.hex_f7.Thm_Auto_aux_realInverseFourier_eq_cosineIntegral
public import Theorems.hex_51.hex_24.Thm_Auto_aux_squareRootGaussianDifference_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) (x : ℝ) :
    squareRootGaussianDifference a ha j x =
      diagonalSquareRoot (a (j - 1)) (a j) x := by
  simpa only [squareRootGaussianDifference, diagonalSquareRoot,
    diagonalSquareRootFrequency] using
    (aux_realInverseFourier_eq_cosineIntegral
      (aux_squareRootGaussianDifference_integrable ha j) x).symm
end Auto
