-- Prove2me | solution 1 for Auto.sq_integral_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:00:50.180206+00:00
-- url     : https://prove2.me/submissions/ccf86d1f-7bdd-45c0-8d93-aacab04b06bd

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {μ : Measure α} {F G : α → ℝ}
    (hF : Integrable (fun x ↦ F x ^ 2) μ) (hG : Integrable (fun x ↦ G x ^ 2) μ)
    (hFG : Integrable (fun x ↦ F x * G x) μ) :
    (∫ x, F x * G x ∂μ) ^ 2 ≤ (∫ x, F x ^ 2 ∂μ) * ∫ x, G x ^ 2 ∂μ := by
  set a := ∫ x, G x ^ 2 ∂μ with ha'
  set b := ∫ x, F x * G x ∂μ with hb'
  set c := ∫ x, F x ^ 2 ∂μ with hc'
  have key : ∀ t : ℝ, 0 ≤ c - 2 * t * b + t ^ 2 * a := by
    intro t
    have hnn : 0 ≤ ∫ x, (F x - t * G x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have hexp : (∫ x, (F x - t * G x) ^ 2 ∂μ) = c - 2 * t * b + t ^ 2 * a := by
      have h1 : ∀ x : α, (F x - t * G x) ^ 2
          = F x ^ 2 - 2 * t * (F x * G x) + t ^ 2 * G x ^ 2 := fun x ↦ by ring
      have e0 : Integrable (fun x ↦ 2 * t * (F x * G x)) μ := hFG.const_mul _
      have e1 : Integrable (fun x ↦ t ^ 2 * G x ^ 2) μ := hG.const_mul _
      have e2 : Integrable (fun x ↦ F x ^ 2 - 2 * t * (F x * G x)) μ := hF.sub e0
      rw [integral_congr_ae (Filter.Eventually.of_forall h1),
        integral_add e2 e1, integral_sub hF e0,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    linarith [hexp ▸ hnn]
  have hann : 0 ≤ a := integral_nonneg fun x ↦ sq_nonneg _
  rcases eq_or_lt_of_le hann with h | h
  · have hb : b = 0 := by
      by_contra hb
      have h2 := key ((c + 1) / (2 * b))
      rw [← h] at h2
      have he : (2:ℝ) * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp
      rw [he] at h2
      linarith
    rw [hb, ← h]
    simp
  · have hne : a ≠ 0 := ne_of_gt h
    have hk := key (b / a)
    have he : c - 2 * (b / a) * b + (b / a) ^ 2 * a = (a * c - b ^ 2) / a := by
      field_simp
      ring
    rw [he] at hk
    have h2 : 0 ≤ a * c - b ^ 2 := by
      have h3 := mul_nonneg hk h.le
      rwa [div_mul_cancel₀ _ hne] at h3
    nlinarith [h2]
end Auto
