-- Prove2me | solution 1 for Besicovitch.DenseUnivariate.abs_eval_le_coefficientL1Norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:54:48.003739+00:00
-- url     : https://prove2.me/submissions/8674ad6b-685a-4bbf-a39f-6b2746a4c558

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate
namespace Besicovitch.DenseUnivariate
theorem _root_.solution (p : DenseUnivariate) {x : ℝ} (hx : |x| ≤ 1) :
    |eval p x| ≤ (coefficientL1Norm p : ℝ) := by
  induction p with
  | nil => simp [eval, coefficientL1Norm]
  | cons a p hp =>
      rw [eval, coefficientL1Norm, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_abs]
      calc
        |(a : ℝ) + x * eval p x| ≤ |(a : ℝ)| + |x| * |eval p x| := by
          simpa only [abs_mul] using abs_add_le (a : ℝ) (x * eval p x)
        _ ≤ |(a : ℝ)| + |eval p x| := by
          gcongr
          exact mul_le_of_le_one_left (abs_nonneg _) hx
        _ ≤ |(a : ℝ)| + (coefficientL1Norm p : ℝ) := add_le_add_right hp _
end Besicovitch.DenseUnivariate
