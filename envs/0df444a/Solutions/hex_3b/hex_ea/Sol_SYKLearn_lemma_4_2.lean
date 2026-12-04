-- Prove2me | solution 1 for SYKLearn.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T23:56:09.667178+00:00
-- url     : https://prove2.me/submissions/dd704942-8bb5-456e-af4b-9ed3ac383e95

import Mathlib
import Definitions.hex_2d.hex_ef.Def_SYKLearn_Experiment

noncomputable section

open SYKLearn

namespace SYKLearnAux

theorem core (β δ c : ℝ) (hβ : 0 < β) (hδ : 0 < δ) (hc0 : 0 ≤ c) (hc : c ≤ β⁻¹) :
    (∀ a : ℝ, 0 ≤ deriv (fun a => -Real.exp (-(β * a * δ)) * c) a) ∧
    Monotone (fun a => -Real.exp (-(β * a * δ)) * c) ∧
    (∀ a b : ℝ, 1 / 2 ≤ a → 1 / 2 ≤ b →
      |(-Real.exp (-(β * b * δ)) * c) - (-Real.exp (-(β * a * δ)) * c)| ≤
        2 / (Real.exp 1 * β) * |b - a|) ∧
    Continuous (fun a => -Real.exp (-(β * a * δ)) * c) := by
  set f : ℝ → ℝ := fun a => -Real.exp (-(β * a * δ)) * c with hf
  have hd : ∀ a, HasDerivAt f (Real.exp (-(β * a * δ)) * (β * δ) * c) a := by
    intro a
    have h1 : HasDerivAt (fun a : ℝ => -(β * a * δ)) (-(β * δ)) a := by
      have h0 : HasDerivAt (fun a : ℝ => -(β * a * δ)) (-(β * 1 * δ)) a :=
        (((hasDerivAt_id a).const_mul β).mul_const δ).neg
      rw [mul_one] at h0
      exact h0
    have h2 := (h1.exp.neg).mul_const c
    exact h2.congr_deriv (by ring)
  have hderiv : ∀ a, deriv f a = Real.exp (-(β * a * δ)) * (β * δ) * c := fun a => (hd a).deriv
  have hk : 0 < β * δ := mul_pos hβ hδ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    rw [hderiv]
    positivity
  · exact monotone_of_deriv_nonneg (fun a => (hd a).differentiableAt)
      (fun a => by rw [hderiv]; positivity)
  · intro a b ha hb
    have hbound : ∀ x ∈ Set.Ici (1 / 2 : ℝ), ‖deriv f x‖ ≤ 2 / (Real.exp 1 * β) := by
      intro x hx
      have hx' : (1 / 2 : ℝ) ≤ x := hx
      rw [hderiv, Real.norm_of_nonneg (by positivity)]
      have hE : Real.exp (-(β * x * δ)) ≤ Real.exp (-(β * δ / 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hx')]
      have hE2 : Real.exp (β * δ / 2) * Real.exp (-(β * δ / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : β * δ / 2 ≤ Real.exp (β * δ / 2) * Real.exp (-1) := by
        have h := Real.add_one_le_exp (β * δ / 2 - 1)
        rw [← Real.exp_add]
        have e : β * δ / 2 + -1 = β * δ / 2 - 1 := by ring
        rw [e]
        linarith
      have h4 : β * δ / 2 * Real.exp (-(β * δ / 2)) ≤ Real.exp (-1) := by
        have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(β * δ / 2))).le
        rwa [mul_right_comm, hE2, one_mul] at this
      have hpos : 0 < Real.exp (-(β * x * δ)) := Real.exp_pos _
      have hβi : 0 < β⁻¹ := inv_pos.mpr hβ
      calc Real.exp (-(β * x * δ)) * (β * δ) * c
          ≤ Real.exp (-(β * δ / 2)) * (β * δ) * β⁻¹ := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hE hk.le) hc hc0
            positivity
        _ = 2 * (β * δ / 2 * Real.exp (-(β * δ / 2))) * β⁻¹ := by ring
        _ ≤ 2 * Real.exp (-1) * β⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ hβi.le
            linarith
        _ = 2 / (Real.exp 1 * β) := by
            rw [Real.exp_neg]
            field_simp
    have h := (convex_Ici (1 / 2 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hd x).differentiableAt) hbound ha hb
    simpa [Real.norm_eq_abs, hf] using h
  · exact continuous_iff_continuousAt.mpr fun a => (hd a).continuousAt

end SYKLearnAux

theorem solution (β : ℝ) (hβ : 0 < β) (δ : ℝ) :
    (∀ a : ℝ, 0 ≤ deriv (fun a => score β a δ) a) ∧
    Monotone (fun a => score β a δ) ∧
    (∀ a b : ℝ, 1 / 2 ≤ a → 1 / 2 ≤ b →
      |score β b δ - score β a δ| ≤ 2 / (Real.exp 1 * β) * |b - a|) ∧
    Continuous (fun a => score β a δ) := by
  have hpos : 0 ≤ 2 / (Real.exp 1 * β) := by positivity
  rcases lt_trichotomy δ 0 with h | h | h
  · have hs : ∀ a, score β a δ = min |δ| β⁻¹ := by
      intro a
      simp [score, h]
    simp only [hs]
    exact ⟨fun a => by simp, monotone_const,
      fun a b _ _ => by simpa using mul_nonneg hpos (abs_nonneg (b - a)), continuous_const⟩
  · have hs : ∀ a, score β a δ = 0 := by
      intro a
      simp [score, h]
    simp only [hs]
    exact ⟨fun a => by simp, monotone_const,
      fun a b _ _ => by simpa using mul_nonneg hpos (abs_nonneg (b - a)), continuous_const⟩
  · have hs : ∀ a, score β a δ = -Real.exp (-(β * a * δ)) * min |δ| β⁻¹ := by
      intro a
      simp [score, h, not_lt.mpr h.le]
    simp only [hs]
    exact SYKLearnAux.core β δ _ hβ h (le_min (abs_nonneg _) (inv_pos.mpr hβ).le)
      (min_le_right _ _)
