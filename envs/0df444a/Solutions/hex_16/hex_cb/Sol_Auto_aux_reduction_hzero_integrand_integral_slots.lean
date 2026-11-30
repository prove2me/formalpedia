-- Prove2me | solution 1 for Auto.aux_reduction_hzero_integrand_integral_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:51:45.67789+00:00
-- url     : https://prove2.me/submissions/373363fd-8574-4079-b169-278509762851

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_73.hex_86.Thm_Auto_aux_reduction_hzero_u0_integrable
public import Theorems.hex_7e.hex_4b.Thm_Auto_aux_reduction_hzero_u1_integrable
public import Theorems.hex_34.hex_80.Thm_Auto_aux_reduction_hzero_u0_two_epsilon_slots
public import Theorems.hex_15.hex_20.Thm_Auto_aux_reduction_hzero_u1_two_epsilon_slots

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ) :
    (∫ p : ℝ, aux_reduction_hzero_integrand D q j w0 w1 p) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        ∑ slot : Fin 8,
          aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by
  have hd0 : 0 < D.a (j - 1) := D.a_spaced (j - 1) |>.1
  have hd1 : 0 < D.a j := D.a_spaced j |>.1
  have ht0 : 0 < q.left j := q.left_spaced j |>.1
  have ht1 : 0 < q.right j := q.right_spaced j |>.1
  by_cases hq : q.orientation = 0
  · have h0 := aux_reduction_hzero_u0_integrable (D.a (j - 1)) (q.left j) (q.right j)
      w0 w1 hd0 ht0 ht1
    have h1 := aux_reduction_hzero_u0_integrable (D.a j) (q.left j) (q.right j)
      w0 w1 hd1 ht0 ht1
    rw [show (fun p : ℝ => aux_reduction_hzero_integrand D q j w0 w1 p) =
      fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p) +
          scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p) by
      funext p
      simp [aux_reduction_hzero_integrand, hq], integral_add h0 h1]
    exact aux_reduction_hzero_u0_two_epsilon_slots D q j w0 w1 hq
  · have hq1 : q.orientation = 1 := by
      omega
    have h0 := aux_reduction_hzero_u1_integrable (D.a (j - 1)) (q.left j) (q.right j)
      w0 w1 hd0 ht0 ht1
    have h1 := aux_reduction_hzero_u1_integrable (D.a j) (q.left j) (q.right j)
      w0 w1 hd1 ht0 ht1
    rw [show (fun p : ℝ => aux_reduction_hzero_integrand D q j w0 w1 p) =
      fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) by
      funext p
      simp [aux_reduction_hzero_integrand, hq], integral_add h0 h1]
    exact aux_reduction_hzero_u1_two_epsilon_slots D q j w0 w1 hq1
end Auto
