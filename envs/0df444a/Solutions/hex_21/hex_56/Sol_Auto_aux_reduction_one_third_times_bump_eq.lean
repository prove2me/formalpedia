-- Prove2me | solution 1 for Auto.aux_reduction_one_third_times_bump_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:44:33.914217+00:00
-- url     : https://prove2.me/submissions/a4078223-104a-483f-9683-7efbc2ee9a3d

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (t x : ℝ) (ht : 0 < t) :
    Real.rpow (1 + t⁻¹ * |x|) (1 / 3 : ℝ) *
      scaledBracketBumpReal (3 / 2 : ℝ) t x =
    scaledBracketBumpReal (7 / 6 : ℝ) t x := by
  let z : ℝ := 1 + t⁻¹ * |x|
  have hz : 0 < z := by
    dsimp [z]
    positivity
  have habs : |t⁻¹ * x| = t⁻¹ * |x| := by
    rw [abs_mul, abs_inv, abs_of_pos ht]
  unfold scaledBracketBumpReal
  rw [habs]
  change Real.rpow z (1 / 3 : ℝ) *
      (t⁻¹ * Real.rpow z (-(3 / 2 : ℝ))) =
    t⁻¹ * Real.rpow z (-(7 / 6 : ℝ))
  calc
    Real.rpow z (1 / 3 : ℝ) *
        (t⁻¹ * Real.rpow z (-(3 / 2 : ℝ))) =
      t⁻¹ * (Real.rpow z (1 / 3 : ℝ) * Real.rpow z (-(3 / 2 : ℝ))) := by ring
    _ = t⁻¹ * Real.rpow z ((1 / 3 : ℝ) + (-(3 / 2 : ℝ))) := by
      exact congrArg (fun y : ℝ => t⁻¹ * y)
        (Real.rpow_add hz (1 / 3 : ℝ) (-(3 / 2 : ℝ))).symm
    _ = t⁻¹ * Real.rpow z (-(7 / 6 : ℝ)) := by
      congr 2
      norm_num
end Auto
