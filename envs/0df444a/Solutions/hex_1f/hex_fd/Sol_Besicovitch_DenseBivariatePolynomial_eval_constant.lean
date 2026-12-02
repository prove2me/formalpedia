-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.eval_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:07.471259+00:00
-- url     : https://prove2.me/submissions/6e166408-27ae-4a08-99e1-8cf180105e60

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (a : ℚ) (x y : ℝ) : eval (constant a) x y = a := by
  simp [constant, eval, DenseUnivariate.eval]
end Besicovitch.DenseBivariatePolynomial
