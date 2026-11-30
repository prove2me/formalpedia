-- Prove2me | solution 1 for Auto.aux_uniPairProfile_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:43:33.259137+00:00
-- url     : https://prove2.me/submissions/c534bfd7-9855-44ad-87c7-db0fa1f43711

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_ff.hex_21.Thm_Auto_aux_uniPairK_nonneg
public import Theorems.hex_88.hex_eb.Thm_Auto_aux_standardBumpConvolution_nonneg
public import Theorems.hex_c1.hex_0d.Thm_Auto_aux_standardBumpFiniteDensity_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) : 0 ≤ aux_uniPairProfile x := by
  apply aux_standardBumpConvolution_nonneg aux_uniPairDensity aux_uniPairK
  · exact fun y => aux_standardBumpFiniteDensity_nonneg 4 y
  · exact aux_uniPairK_nonneg
end Auto
