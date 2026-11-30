-- Prove2me | solution 1 for Auto.aux_uniPairA_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:58:52.819348+00:00
-- url     : https://prove2.me/submissions/7b1dc2d4-0eba-423f-88d0-fba4affe58ca

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_35.hex_b2.Thm_Auto_aux_uniPairA_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : HasCompactSupport aux_uniPairA := by
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc aux_uniPairA_support
end Auto
