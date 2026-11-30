-- Prove2me | solution 1 for Auto.sq_integral_weighted_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:09.379304+00:00
-- url     : https://prove2.me/submissions/d8e9c6b7-f387-4513-83a5-05aa5a61e203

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
theorem _root_.solution {w g : ℝ → ℝ} (hw : Continuous w) (hg : Continuous g)
    (hw0 : ∀ θ, 0 ≤ w θ) :
    (∫ θ in (0:ℝ)..1, w θ * g θ) ^ 2
      ≤ (∫ θ in (0:ℝ)..1, w θ) * ∫ θ in (0:ℝ)..1, w θ * g θ ^ 2 := by
  have hiw : IntervalIntegrable w volume 0 1 := hw.intervalIntegrable _ _
  have hiwg : IntervalIntegrable (fun θ ↦ w θ * g θ) volume 0 1 :=
    (hw.mul hg).intervalIntegrable _ _
  have hiwg2 : IntervalIntegrable (fun θ ↦ w θ * g θ ^ 2) volume 0 1 :=
    (hw.mul (hg.pow 2)).intervalIntegrable _ _
  set a := ∫ θ in (0:ℝ)..1, w θ with ha'
  set b := ∫ θ in (0:ℝ)..1, w θ * g θ with hb'
  set c := ∫ θ in (0:ℝ)..1, w θ * g θ ^ 2 with hc'
  have key : ∀ t : ℝ, 0 ≤ c - 2 * t * b + t ^ 2 * a := by
    intro t
    have hnn : 0 ≤ ∫ θ in (0:ℝ)..1, w θ * (g θ - t) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num)
        (fun θ _ ↦ mul_nonneg (hw0 θ) (sq_nonneg _))
    have hexp : (∫ θ in (0:ℝ)..1, w θ * (g θ - t) ^ 2) = c - 2 * t * b + t ^ 2 * a := by
      have h1 : ∀ θ : ℝ, w θ * (g θ - t) ^ 2
          = w θ * g θ ^ 2 - 2 * t * (w θ * g θ) + t ^ 2 * w θ := fun θ ↦ by ring
      rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ),
        intervalIntegral.integral_add (hiwg2.sub (hiwg.const_mul _)) (hiw.const_mul _),
        intervalIntegral.integral_sub hiwg2 (hiwg.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith [hexp ▸ hnn]
  have hann : 0 ≤ a :=
    intervalIntegral.integral_nonneg (by norm_num) (fun θ _ ↦ hw0 θ)
  rcases eq_or_lt_of_le hann with h | h
  · have hb : b = 0 := by
      by_contra hb
      have h2 := key ((c + 1) / (2 * b))
      rw [← h] at h2
      have : (2 : ℝ) * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp
      rw [this] at h2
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
    linarith
end Auto
