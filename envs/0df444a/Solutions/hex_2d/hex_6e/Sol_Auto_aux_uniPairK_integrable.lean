-- Prove2me | solution 1 for Auto.aux_uniPairK_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:19:55.358842+00:00
-- url     : https://prove2.me/submissions/1e1937fc-ef33-4b76-b78a-03e773680bd4

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : Integrable aux_uniPairK := by
  exact aux_uniPairKappa.integrable_normed
end Auto
