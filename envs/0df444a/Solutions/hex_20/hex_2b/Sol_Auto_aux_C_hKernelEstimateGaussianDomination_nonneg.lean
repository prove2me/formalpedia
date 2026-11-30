-- Prove2me | solution 1 for Auto.aux_C_hKernelEstimateGaussianDomination_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:28:30.242992+00:00
-- url     : https://prove2.me/submissions/582fa215-7db8-4e7d-a56a-13ad70827fe5

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_22.hex_40.Thm_Auto_aux_twoBumpEstimate_two_two


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    0 ≤ C_hKernelEstimateGaussianDomination := by
  rw [C_hKernelEstimateGaussianDomination, C_diagonalSquareRoot,
    aux_twoBumpEstimate_two_two]
  positivity
end Auto
