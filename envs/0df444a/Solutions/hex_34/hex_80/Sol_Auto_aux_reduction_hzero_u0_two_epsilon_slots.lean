-- Prove2me | solution 1 for Auto.aux_reduction_hzero_u0_two_epsilon_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:50:36.450371+00:00
-- url     : https://prove2.me/submissions/ab87afca-e6b3-4d1f-a4a5-31dc7370edc7

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_df.hex_aa.Thm_Auto_aux_reduction_hzero_u0_per_epsilon
public import Theorems.hex_7b.hex_b2.Thm_Auto_aux_reduction_hzero_u0_slots

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ)
    (hqu : q.orientation = 0) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)) +
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        ∑ slot : Fin 8,
          aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by
  have hd0 : 0 < D.a (j - 1) := D.a_spaced (j - 1) |>.1
  have hd1 : 0 < D.a j := D.a_spaced j |>.1
  have ht0 : 0 < q.left j := q.left_spaced j |>.1
  have ht1 : 0 < q.right j := q.right_spaced j |>.1
  have he0 := aux_reduction_hzero_u0_per_epsilon
    (D.a (j - 1)) (q.left j) (q.right j) w0 w1 hd0 ht0 ht1
  have he1 := aux_reduction_hzero_u0_per_epsilon
    (D.a j) (q.left j) (q.right j) w0 w1 hd1 ht0 ht1
  rw [aux_reduction_hzero_u0_slots D q j w0 w1 hqu]
  calc
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)) +
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)) ≤
        (2 : ℝ) ^ (9 : ℕ) *
          (scaledBracketBumpReal (7 / 6 : ℝ)
              (max (D.a (j - 1)) (q.left j)) (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w0 + w1) +
            scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ)
                (max (D.a (j - 1)) (q.right j)) (w0 + w1) +
            scaledBracketBumpReal (7 / 6 : ℝ)
                (max (D.a (j - 1)) (q.left j)) (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
            scaledBracketBumpReal (7 / 6 : ℝ)
                (max (D.a (j - 1)) (q.right j)) (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * w1) +
            scaledBracketBumpReal (7 / 6 : ℝ)
                (max (D.a j) (q.left j)) (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w0 + w1) +
            scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ)
                (max (D.a j) (q.right j)) (w0 + w1) +
            scaledBracketBumpReal (7 / 6 : ℝ)
                (max (D.a j) (q.left j)) (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
            scaledBracketBumpReal (7 / 6 : ℝ)
                (max (D.a j) (q.right j)) (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * w1)) := by
      simpa [mul_add, add_assoc] using add_le_add he0 he1
    _ = _ := by ring
end Auto
