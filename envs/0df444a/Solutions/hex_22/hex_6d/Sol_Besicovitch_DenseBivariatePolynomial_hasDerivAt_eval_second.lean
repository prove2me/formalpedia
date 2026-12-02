-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.hasDerivAt_eval_second
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:46.510229+00:00
-- url     : https://prove2.me/submissions/d0bac94d-cfe0-4aa9-8e4f-c40fc9e59ee4

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_62.hex_0a.Thm_Besicovitch_DenseUnivariate_hasDerivAt_eval

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (p : DenseBivariatePolynomial) (x y : ℝ) :
    letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
    letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
    HasDerivAt (fun v ↦ eval p x v) (eval (derivSecond p) x y) y := by
  letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
  letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
  induction p with
  | nil => simpa [eval, derivSecond] using hasDerivAt_const y (0 : ℝ)
  | cons a p hp =>
      convert (DenseUnivariate.hasDerivAt_eval a y).add ((hasDerivAt_const y x).mul hp) using 1
      · ext z
        simp [eval]
      · simp [derivSecond, eval]
end Besicovitch.DenseBivariatePolynomial
