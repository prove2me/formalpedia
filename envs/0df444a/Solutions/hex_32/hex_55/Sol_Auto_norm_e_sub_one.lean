-- Prove2me | solution 1 for Auto.norm_e_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:01:21.339727+00:00
-- url     : https://prove2.me/submissions/8df97a9e-52b7-4a7e-a6d8-0dfe1a7f06b3

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (θ : ℝ) : ‖e θ - 1‖ = 2 * |Real.sin (π * θ)| := by
  have he : e θ = Complex.exp ((2 * π * θ : ℝ) * I) := by
    rw [e]; congr 1; push_cast; ring
  have hs : Real.sin (2 * π * θ) = 2 * Real.sin (π * θ) * Real.cos (π * θ) := by
    rw [show 2 * π * θ = 2 * (π * θ) by ring, Real.sin_two_mul]
  have hc : Real.cos (2 * π * θ) = Real.cos (π * θ) ^ 2 - Real.sin (π * θ) ^ 2 := by
    rw [show 2 * π * θ = 2 * (π * θ) by ring, Real.cos_two_mul']
  have hpy := Real.sin_sq_add_cos_sq (π * θ)
  rw [he, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
  have hsq : (Real.cos (2 * π * θ) - 1) * (Real.cos (2 * π * θ) - 1)
      + Real.sin (2 * π * θ) * Real.sin (2 * π * θ) = (2 * |Real.sin (π * θ)|) ^ 2 := by
    rw [hs, hc, mul_pow, sq_abs]
    nlinarith [hpy]
  rw [hsq, Real.sqrt_sq (by positivity)]
end Auto
