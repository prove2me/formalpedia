-- Prove2me | solution 1 for Besicovitch.DenseUnivariate.eval_deriv_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:17.318811+00:00
-- url     : https://prove2.me/submissions/f9003ac1-7568-4265-b8d2-f4441cb9d437

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_da.hex_37.Thm_Besicovitch_DenseUnivariate_eval_add

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate
namespace Besicovitch.DenseUnivariate
theorem _root_.solution (a : ℚ) (p : DenseUnivariate) (x : ℝ) :
    eval (deriv (a :: p)) x = eval p x + x * eval (deriv p) x := by
  simp [deriv, eval_add, eval]
end Besicovitch.DenseUnivariate
