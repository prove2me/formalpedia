-- Prove2me | solution 1 for Auto.aux_uniPairPhase_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:51:22.219287+00:00
-- url     : https://prove2.me/submissions/1b2c5604-77a8-4b0b-8c2f-a23dee7ab328

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_39.hex_0c.Thm_Auto_aux_uniPairProfile_nonneg
public import Theorems.hex_44.hex_8d.Thm_Auto_aux_uniPairProfile_le_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    aux_uniPairPhase x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  unfold aux_uniPairPhase
  have h0 : 0 ≤ 1 - aux_uniPairProfile x := sub_nonneg.mpr
    (aux_uniPairProfile_le_one x)
  have h1 : 1 - aux_uniPairProfile x ≤ 1 := by
    linarith [aux_uniPairProfile_nonneg x]
  constructor
  · exact mul_nonneg (by positivity) h0
  · calc
      (Real.pi / 2) * (1 - aux_uniPairProfile x) ≤ (Real.pi / 2) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.pi / 2 := by ring
end Auto
