-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.abs_eval_le_coefficientL1Norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:16.867704+00:00
-- url     : https://prove2.me/submissions/a16f3ccb-07ed-4266-826d-e61fd847371f

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_10.hex_d8.Thm_Besicovitch_DenseUnivariate_abs_eval_le_coefficientL1Norm

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (p : DenseBivariatePolynomial) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |eval p x y| ≤ (coefficientL1Norm p : ℝ) := by
  induction p with
  | nil => simp [eval, coefficientL1Norm]
  | cons a p hp =>
      rw [eval, coefficientL1Norm, List.map_cons, List.sum_cons, Rat.cast_add]
      calc
        |DenseUnivariate.eval a y + x * eval p x y| ≤
            |DenseUnivariate.eval a y| + |x| * |eval p x y| := by
          simpa only [abs_mul] using abs_add_le (DenseUnivariate.eval a y) (x * eval p x y)
        _ ≤ (DenseUnivariate.coefficientL1Norm a : ℝ) + |eval p x y| := by
          gcongr
          · exact DenseUnivariate.abs_eval_le_coefficientL1Norm a hy
          · exact mul_le_of_le_one_left (abs_nonneg _) hx
        _ ≤ (DenseUnivariate.coefficientL1Norm a : ℝ) +
            (coefficientL1Norm p : ℝ) := add_le_add_right hp _
end Besicovitch.DenseBivariatePolynomial
