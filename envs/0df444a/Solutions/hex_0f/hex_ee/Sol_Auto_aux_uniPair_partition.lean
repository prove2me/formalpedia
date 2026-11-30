-- Prove2me | solution 1 for Auto.aux_uniPair_partition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:29:20.122096+00:00
-- url     : https://prove2.me/submissions/9dc48b93-f5b8-4d93-a06c-e0140b6eb795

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
theorem _root_.solution (x : ℝ) :
    aux_uniPairA x ^ 2 + (1 - aux_uniPairB x) ^ 2 = 1 := by
  unfold aux_uniPairA aux_uniPairB aux_uniPairAReal aux_uniPairBReal
  push_cast
  convert Complex.cos_sq_add_sin_sq (aux_uniPairPhase x : ℂ) using 1; ring
end Auto
