-- Prove2me | solution 1 for Auto.fourierInv_dilate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:45:55.116012+00:00
-- url     : https://prove2.me/submissions/46843810-1116-49eb-8718-7044b51d8f8b

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
namespace Auto
theorem _root_.solution (Φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕⁻ (fun x ↦ Φ (a⁻¹ * x)) w = a • 𝓕⁻ Φ (a * w) := by
  have hane : a ≠ 0 := ne_of_gt ha
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  have hkey := MeasureTheory.Measure.integral_comp_mul_left
    (fun v : ℝ ↦ (Complex.exp ((↑(2 * Real.pi * (inner ℝ v w : ℝ)) * Complex.I))) • Φ (a⁻¹ * v)) a
  have hsimp : ∀ x : ℝ,
      (Complex.exp ((↑(2 * Real.pi * (inner ℝ (a * x) w : ℝ)) * Complex.I))) • Φ (a⁻¹ * (a * x))
        = (Complex.exp ((↑(2 * Real.pi * (inner ℝ x (a * w) : ℝ)) * Complex.I))) • Φ x := by
    intro x
    have hax : a⁻¹ * (a * x) = x := by field_simp
    rw [hax]
    have hinner : (inner ℝ (a * x) w : ℝ) = (inner ℝ x (a * w) : ℝ) := by
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      ring
    rw [hinner]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsimp)] at hkey
  rw [hkey, abs_of_pos (inv_pos.mpr ha), smul_smul, mul_inv_cancel₀ hane, one_smul]
end Auto
