-- Prove2me | solution 1 for Auto.squareRootGaussianDifference_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:24.980148+00:00
-- url     : https://prove2.me/submissions/a3afee8e-cb83-465a-a342-4da98f4589ca

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_1a.hex_aa.Thm_Auto_aux_squareRootGaussianDifference_eq_diagonalSquareRoot
public import Theorems.hex_4a.hex_4a.Thm_Auto_diagonalSquareRoot_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) :
    MemW0 (squareRootGaussianDifference a ha j) := by
  rw [show squareRootGaussianDifference a ha j =
    diagonalSquareRoot (a (j - 1)) (a j) by
      funext x
      exact aux_squareRootGaussianDifference_eq_diagonalSquareRoot ha j x]
  apply diagonalSquareRoot_memW0
  · exact mul_pos (by norm_num) (ha (j - 1)).1
  · simpa using (ha (j - 1)).2
end Auto
