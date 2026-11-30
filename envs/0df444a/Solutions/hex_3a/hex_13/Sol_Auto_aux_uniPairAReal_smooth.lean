-- Prove2me | solution 1 for Auto.aux_uniPairAReal_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:54:52.179218+00:00
-- url     : https://prove2.me/submissions/5d01a4c4-6702-415f-87c7-b13900379c20

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_d3.hex_9d.Thm_Auto_aux_uniPairPhase_smooth

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairAReal := by
  exact Real.contDiff_cos.comp aux_uniPairPhase_smooth
end Auto
