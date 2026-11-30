-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_scaledBracketBump_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:35:13.427313+00:00
-- url     : https://prove2.me/submissions/538a8c32-1081-468f-93ed-573cfea73b46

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
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution (N : ℕ) (s x : ℝ) :
    scaledBracketBump N s (-x) = scaledBracketBump N s x := by
  unfold scaledBracketBump
  rw [show s⁻¹ * -x = -(s⁻¹ * x) by ring, abs_neg]
end Auto.aux_caseTwo
