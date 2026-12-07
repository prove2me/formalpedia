-- Prove2me | solution 1 for DbarRegularity.eLpNorm_le_of_norm_le_const_add_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T10:45:28.348508+00:00
-- url     : https://prove2.me/submissions/5d6a2c8b-5263-49ab-9ad2-bbf2ef71c3bc

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib



namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

theorem eLpNorm_le_of_norm_le_const_add_mul_norm_aux {α E F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (g : α → E) (u : α → F) (w : α → G)
    (hu : AEStronglyMeasurable u μ) (hw : AEStronglyMeasurable w μ) (c₀ c₁ c₂ : ℝ)
    (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ c₀ + c₁ * ‖u x‖ + c₂ * ‖w x‖) :
    eLpNorm g p μ ≤ ENNReal.ofReal c₀ * μ Set.univ ^ (1 / p.toReal) +
      ENNReal.ofReal c₁ * eLpNorm u p μ + ENNReal.ofReal c₂ * eLpNorm w p μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have mu : AEStronglyMeasurable (fun x => c₁ * ‖u x‖) μ := hu.norm.const_mul c₁
  have mw : AEStronglyMeasurable (fun x => c₂ * ‖w x‖) μ := hw.norm.const_mul c₂
  have e1 : eLpNorm (fun x => c₁ * ‖u x‖) p μ = ENNReal.ofReal c₁ * eLpNorm u p μ := by
    have : (fun x => c₁ * ‖u x‖) = c₁ • fun x => ‖u x‖ := rfl
    rw [this, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal h₁]
  have e2 : eLpNorm (fun x => c₂ * ‖w x‖) p μ = ENNReal.ofReal c₂ * eLpNorm w p μ := by
    have : (fun x => c₂ * ‖w x‖) = c₂ • fun x => ‖w x‖ := rfl
    rw [this, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal h₂]
  have e0 : eLpNorm (fun _ : α => c₀) p μ = ENNReal.ofReal c₀ * μ Set.univ ^ (1 / p.toReal) := by
    rw [eLpNorm_const' _ hp0 hp', Real.enorm_eq_ofReal h₀]
  calc eLpNorm g p μ ≤ eLpNorm (fun x => c₀ + c₁ * ‖u x‖ + c₂ * ‖w x‖) p μ :=
        eLpNorm_mono_ae_real h
    _ ≤ eLpNorm (fun x => c₀ + c₁ * ‖u x‖) p μ + eLpNorm (fun x => c₂ * ‖w x‖) p μ :=
        eLpNorm_add_le (aestronglyMeasurable_const.add mu) mw hp
    _ ≤ (eLpNorm (fun _ : α => c₀) p μ + eLpNorm (fun x => c₁ * ‖u x‖) p μ) +
          eLpNorm (fun x => c₂ * ‖w x‖) p μ := by
        gcongr
        exact eLpNorm_add_le aestronglyMeasurable_const mu hp
    _ = _ := by rw [e0, e1, e2]

end DbarRegularity

open DbarRegularity

open MeasureTheory
open scoped ENNReal

theorem solution {α E F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (g : α → E) (u : α → F) (w : α → G)
    (hu : AEStronglyMeasurable u μ) (hw : AEStronglyMeasurable w μ) (c₀ c₁ c₂ : ℝ)
    (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ c₀ + c₁ * ‖u x‖ + c₂ * ‖w x‖) :
    eLpNorm g p μ ≤ ENNReal.ofReal c₀ * μ Set.univ ^ (1 / p.toReal) +
      ENNReal.ofReal c₁ * eLpNorm u p μ + ENNReal.ofReal c₂ * eLpNorm w p μ :=
  eLpNorm_le_of_norm_le_const_add_mul_norm_aux p hp hp' g u w hu hw c₀ c₁ c₂ h₀ h₁ h₂ h
