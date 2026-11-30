-- Prove2me | solution 1 for Auto.aux_uniPairK_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:23:02.4469+00:00
-- url     : https://prove2.me/submissions/733b0ddb-f96a-4606-ba51-033f890ff817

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
theorem _root_.solution : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairK := by
  exact aux_uniPairKappa.contDiff_normed
end Auto
