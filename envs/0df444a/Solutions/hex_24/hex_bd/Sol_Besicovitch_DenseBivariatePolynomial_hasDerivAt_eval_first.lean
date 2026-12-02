-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.hasDerivAt_eval_first
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:20.514212+00:00
-- url     : https://prove2.me/submissions/5fae4f8d-4a59-4303-9c26-3fbd568c9cfc

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_f5.hex_36.Thm_Besicovitch_DenseBivariatePolynomial_eval_derivFirst_cons

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (p : DenseBivariatePolynomial) (x y : ℝ) :
    letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
    letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
    HasDerivAt (fun u ↦ eval p u y) (eval (derivFirst p) x y) x := by
  letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
  letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
  induction p with
  | nil => simpa [eval, derivFirst] using hasDerivAt_const x (0 : ℝ)
  | cons a p hp =>
      convert (hasDerivAt_const x (DenseUnivariate.eval a y)).add
        ((hasDerivAt_id x).mul hp) using 1
      · ext z
        simp [eval]
      · simp [eval_derivFirst_cons]
end Besicovitch.DenseBivariatePolynomial
