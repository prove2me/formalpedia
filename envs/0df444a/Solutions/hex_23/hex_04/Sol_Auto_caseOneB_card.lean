-- Prove2me | solution 1 for Auto.caseOneB_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:30.593133+00:00
-- url     : https://prove2.me/submissions/b5d4a54e-e376-4554-9c0f-05eb81608d70

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution : caseOneB.card ≤ C_gaussianDominationCombinedCard := by
  norm_num [caseOneB, C_gaussianDominationCombinedCard]
end Auto
