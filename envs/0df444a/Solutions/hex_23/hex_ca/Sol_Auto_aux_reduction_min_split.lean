-- Prove2me | solution 1 for Auto.aux_reduction_min_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:41:22.489135+00:00
-- url     : https://prove2.me/submissions/5de0b897-c269-4366-9a7b-a50e06476eb2

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_80.hex_9b.Thm_Auto_aux_reduction_min_one_subadd

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (lam p w1 : ℝ) (hlam : 0 < lam) :
    min 1 (lam⁻¹ * |p|) ≤
      min 1 ((2 * lam)⁻¹ * |-w1 - p|) +
        min 1 ((2 * lam)⁻¹ * |w1 - p|) := by
  let a : ℝ := (2 * lam)⁻¹ * |-w1 - p|
  let b : ℝ := (2 * lam)⁻¹ * |w1 - p|
  have hfactor : 0 ≤ (2 * lam)⁻¹ := inv_nonneg.mpr (by positivity)
  have ha : 0 ≤ a := mul_nonneg hfactor (abs_nonneg _)
  have hb : 0 ≤ b := mul_nonneg hfactor (abs_nonneg _)
  have habs : 2 * |p| ≤ |-w1 - p| + |w1 - p| := by
    calc
      2 * |p| = |(-2 : ℝ) * p| := by rw [abs_mul]; norm_num
      _ = |(-w1 - p) + (w1 - p)| := by congr 1; ring
      _ ≤ |-w1 - p| + |w1 - p| := abs_add_le _ _
  have hlin := mul_le_mul_of_nonneg_left habs hfactor
  have hlin' : lam⁻¹ * |p| ≤ a + b := by
    dsimp [a, b]
    calc
      lam⁻¹ * |p| = (2 * lam)⁻¹ * (2 * |p|) := by
        field_simp [ne_of_gt hlam]
      _ ≤ (2 * lam)⁻¹ * (|-w1 - p| + |w1 - p|) := hlin
      _ = (2 * lam)⁻¹ * |-w1 - p| + (2 * lam)⁻¹ * |w1 - p| := by ring
  calc
    min 1 (lam⁻¹ * |p|) ≤ min 1 (a + b) := min_le_min_left _ hlin'
    _ ≤ min 1 a + min 1 b := aux_reduction_min_one_subadd a b ha hb
    _ = min 1 ((2 * lam)⁻¹ * |-w1 - p|) +
        min 1 ((2 * lam)⁻¹ * |w1 - p|) := by rfl
end Auto
