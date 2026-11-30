-- Prove2me | solution 1 for Auto.caseOne_within_sqrt_two_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:45:16.597594+00:00
-- url     : https://prove2.me/submissions/2f5bad07-af5d-484f-acce-ddd56ed860d7

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_93.hex_be.Thm_Auto_aux_spacedSequence_monotone


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (a : ℤ → ℝ) (ha : SpacedSequence a) :
    WithinSequenceDistance a (fun j => Real.sqrt 2 * a j) 1 := by
  have hsqrt_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_one : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hsqrt_two : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  intro j
  constructor
  · calc
      a (j - 1) ≤ a j := aux_spacedSequence_monotone ha (by omega)
      _ ≤ Real.sqrt 2 * a j := by
        exact le_mul_of_one_le_left (le_of_lt (ha j).1) hsqrt_one
  · calc
      Real.sqrt 2 * a j ≤ 2 * a j :=
        mul_le_mul_of_nonneg_right hsqrt_two (le_of_lt (ha j).1)
      _ ≤ a (j + 1) := (ha j).2
end Auto
