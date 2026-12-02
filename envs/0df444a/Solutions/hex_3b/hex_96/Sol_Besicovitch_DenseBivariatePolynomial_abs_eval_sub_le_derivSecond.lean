-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.abs_eval_sub_le_derivSecond
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:27.417077+00:00
-- url     : https://prove2.me/submissions/56606d43-ba3b-40ce-b5da-7430bb78b841

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_10.hex_d8.Thm_Besicovitch_DenseUnivariate_abs_eval_le_coefficientL1Norm
public import Theorems.hex_22.hex_6d.Thm_Besicovitch_DenseBivariatePolynomial_hasDerivAt_eval_second
public import Theorems.hex_43.hex_cb.Thm_Besicovitch_DenseBivariatePolynomial_abs_eval_le_coefficientL1Norm

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (p : DenseBivariatePolynomial) {x y₁ y₂ : ℝ}
    (hx : |x| ≤ 1) (hy₁ : |y₁| ≤ 1) (hy₂ : |y₂| ≤ 1) :
    |eval p x y₂ - eval p x y₁| ≤
      (coefficientL1Norm (derivSecond p) : ℝ) * |y₂ - y₁| := by
  letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
  letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v ↦ eval p x v) (f' := fun v ↦ eval (derivSecond p) x v)
    (fun v _ ↦ (hasDerivAt_eval_second p x v).hasDerivWithinAt)
    (fun v hv ↦ abs_eval_le_coefficientL1Norm (derivSecond p) hx
      (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩)) (abs_le.mp hy₁) (abs_le.mp hy₂)
  simpa only [Real.norm_eq_abs] using h
end Besicovitch.DenseBivariatePolynomial
