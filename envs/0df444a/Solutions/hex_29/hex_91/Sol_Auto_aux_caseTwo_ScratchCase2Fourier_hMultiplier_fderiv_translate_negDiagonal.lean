-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.hMultiplier_fderiv_translate_negDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:58.664511+00:00
-- url     : https://prove2.me/submissions/e05af579-746b-4ea5-834a-00baf63a427c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_df.hex_40.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_fderiv_translate_negDiagonal
public import Theorems.hex_c2.hex_16.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_hMultiplier_diagonal_differentiable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution {n : ℕ}
    (gamma : GeometricParameters n) (i : Fin gamma.k) (j : ℤ)
    (w : ℝ × ℝ) (p : ℝ) :
    fderiv ℝ (fun q : ℝ => hMultiplier gamma i j (w.1 - q, w.2 - q)) p 1 =
      -aux_diagonalDerivative (hMultiplier gamma i j) (w.1 - p, w.2 - p) := by
  apply fderiv_translate_negDiagonal
  exact hMultiplier_diagonal_differentiable gamma i j (w.1 - p, w.2 - p)
end Auto.aux_caseTwo.ScratchCase2Fourier
