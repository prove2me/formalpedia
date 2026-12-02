-- Prove2me | solution 1 for Besicovitch.DenseUnivariate.eval_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:05.508306+00:00
-- url     : https://prove2.me/submissions/636d8711-34c8-4a4c-9037-e9c74c65c3d5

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
theorem _root_.solution (p : DenseUnivariate) (x : ℝ) : eval (neg p) x = -eval p x := by
  induction p with
  | nil => simp [neg, eval]
  | cons a p hp =>
      simp only [neg] at hp
      simp [neg, eval, hp]
      ring
end Besicovitch.DenseUnivariate
