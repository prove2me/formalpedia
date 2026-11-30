-- Prove2me | solution 1 for Auto.aux_squareRootGaussianDifference_fourier_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:36.91298+00:00
-- url     : https://prove2.me/submissions/9f4e5d42-f5e3-47be-b6ef-467350f200c3

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_53.hex_1b.Thm_Auto_aux_squareRootGaussianDifference_fourier
public import Theorems.hex_ec.hex_0b.Thm_Auto_aux_diagonalSquareRootFrequency_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) (ξ : ℝ) :
    aux_fourierReal (squareRootGaussianDifference a ha j) ξ *
      aux_fourierReal (squareRootGaussianDifference a ha j) (-ξ) =
      (Auto.gaussian (a (j - 1) * ξ) -
        Auto.gaussian (a j * ξ) : ℂ) := by
  rw [aux_squareRootGaussianDifference_fourier ha j ξ,
    aux_squareRootGaussianDifference_fourier ha j (-ξ)]
  have hscale : 2 * a (j - 1) ≤ a j := by
    convert (ha (j - 1)).2 using 1; ring_nf
  have hrad : 0 ≤ Auto.gaussian (a (j - 1) * ξ) -
      Auto.gaussian (a j * ξ) :=
    aux_diagonalSquareRootFrequency_nonneg (by nlinarith [(ha (j - 1)).1]) hscale ξ
  have hneg :
      Real.sqrt (Auto.gaussian (a (j - 1) * -ξ) -
        Auto.gaussian (a j * -ξ)) =
      Real.sqrt (Auto.gaussian (a (j - 1) * ξ) -
        Auto.gaussian (a j * ξ)) := by
    congr 1
    simp [Auto.gaussian]
  rw [hneg]
  norm_cast
  simpa [pow_two] using Real.sq_sqrt hrad
end Auto
