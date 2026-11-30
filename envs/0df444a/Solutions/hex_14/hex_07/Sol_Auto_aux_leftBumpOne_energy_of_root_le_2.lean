-- Prove2me | solution 2 for Auto.aux_leftBumpOne_energy_of_root_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:49:22.627958+00:00
-- url     : https://prove2.me/submissions/39ba4a31-6959-4846-9320-ee0682e5fef8

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (E S V : ℝ≥0∞)
    (h : E ^ ((2 : ℝ)⁻¹) ≤ 2 * S ^ ((2 : ℝ)⁻¹) + V) :
    E ≤ 8 * S + 2 * V ^ (2 : ℝ) := by
  have hsquare := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  have hleft : (E ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) = E := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [hleft] at hsquare
  calc
    E ≤ (2 * S ^ ((2 : ℝ)⁻¹) + V) ^ (2 : ℝ) := hsquare
    _ ≤ (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) *
        (((2 * S ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ)) + V ^ (2 : ℝ)) := by
      exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (p := (2 : ℝ)) (by norm_num)
    _ = 8 * S + 2 * V ^ (2 : ℝ) := by
      rw [show (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) = 2 by norm_num]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      have hterm : (S ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) = S := by
        rw [← ENNReal.rpow_mul]
        norm_num
      rw [hterm]
      norm_num [mul_add]
      congr 1
      · rw [← mul_assoc]
        norm_num
end Auto
