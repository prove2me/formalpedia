-- Prove2me | solution 1 for Auto.reduction_scale_conditions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:32:47.846831+00:00
-- url     : https://prove2.me/submissions/e86f7c0f-4913-4d91-8d7c-8b7c1a26e400

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ) (j : ℤ) :
    0 < rhoLowerScale D.a h j ∧ 0 < rhoUpperScale D.a h j ∧
      2 * ((2 : ℝ) ^ h * D.a (j - 1)) ≤ 2 * rhoLowerScale D.a h j ∧
      2 * rhoLowerScale D.a h j ≤ rhoUpperScale D.a h j ∧
      rhoUpperScale D.a h j ≤ (2 : ℝ) ^ h * D.a j := by
  have hprev : 0 < D.a (j - 1) := (D.a_spaced (j - 1)).1
  have hj : 0 < D.a j := (D.a_spaced j).1
  have hstep : 2 * D.a (j - 1) ≤ D.a j := by
    convert (D.a_spaced (j - 1)).2 using 1; ring_nf
  cases h with
  | zero =>
      have hraw :
          0 < D.a (j - 1) ∧ 0 < D.a j ∧
            2 * D.a (j - 1) ≤ 2 * D.a (j - 1) ∧
            2 * D.a (j - 1) ≤ D.a j ∧ D.a j ≤ D.a j :=
        ⟨hprev, hj, le_rfl, hstep, le_rfl⟩
      simpa [rhoLowerScale, rhoUpperScale] using hraw
  | succ h =>
      have hpow : (2 : ℝ) ^ Nat.succ h = 2 * (2 : ℝ) ^ h := by
        rw [pow_succ]
        ring
      simp only [rhoLowerScale, rhoUpperScale, if_neg (Nat.succ_ne_zero _),
        Nat.succ_sub_one]
      refine ⟨mul_pos (pow_pos (by norm_num) _) hj,
        mul_pos (pow_pos (by norm_num) _) hj, ?_, ?_, le_rfl⟩
      · calc
          2 * ((2 : ℝ) ^ Nat.succ h * D.a (j - 1)) =
              (2 : ℝ) ^ Nat.succ h * (2 * D.a (j - 1)) := by ring
          _ ≤ (2 : ℝ) ^ Nat.succ h * D.a j :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = 2 * ((2 : ℝ) ^ h * D.a j) := by rw [hpow]; ring
      · rw [hpow]
        apply le_of_eq
        ring
end Auto
