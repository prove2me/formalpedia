-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_19_three_axis
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:00:05.535722+00:00
-- url     : https://prove2.me/submissions/532e488b-ecee-48c2-9623-e367f728c742

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

theorem solution :
    (∀ a b c d e f g h s₁ s₂ s₃ : ℂ, s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
      (a - s₁ * e) * (d - s₁ * h) - (b - s₁ * f) * (c - s₁ * g) = 0 →
      (a - s₂ * e) * (d - s₂ * h) - (b - s₂ * f) * (c - s₂ * g) = 0 →
      (a - s₃ * e) * (d - s₃ * h) - (b - s₃ * f) * (c - s₃ * g) = 0 →
      a * d - b * c = 0 ∧ e * h - f * g = 0) ∧
    (∀ C : Fin 2 → Fin 2 → Fin 2 → ℂ, (∀ u v w, C u v w ≠ 0) →
      (∀ w, C 0 0 w * C 1 1 w = C 0 1 w * C 1 0 w) →
      (∀ v, C 0 v 0 * C 1 v 1 = C 0 v 1 * C 1 v 0) →
      (∀ u, C u 0 0 * C u 1 1 = C u 0 1 * C u 1 0) →
      ∃ r₁ r₂ r₃ : ℂ, ∀ u v w : Fin 2,
        C u v w = C 0 0 0 * r₁ ^ u.val * r₂ ^ v.val * r₃ ^ w.val) := by
  refine ⟨?_, ?_⟩
  · intro a b c d e f g h s₁ s₂ s₃ h12 h13 h23 p1 p2 p3
    -- p(s) = α - β s + γ s²
    set α := a * d - b * c
    set β := a * h + e * d - b * g - f * c
    set γ := e * h - f * g
    have q1 : α - β * s₁ + γ * s₁ ^ 2 = 0 := by rw [← p1]; ring
    have q2 : α - β * s₂ + γ * s₂ ^ 2 = 0 := by rw [← p2]; ring
    have q3 : α - β * s₃ + γ * s₃ ^ 2 = 0 := by rw [← p3]; ring
    have r12 : (s₁ - s₂) * (-β + γ * (s₁ + s₂)) = 0 := by linear_combination q1 - q2
    have r13 : (s₁ - s₃) * (-β + γ * (s₁ + s₃)) = 0 := by linear_combination q1 - q3
    have t12 : -β + γ * (s₁ + s₂) = 0 :=
      (mul_eq_zero.mp r12).resolve_left (sub_ne_zero.mpr h12)
    have t13 : -β + γ * (s₁ + s₃) = 0 :=
      (mul_eq_zero.mp r13).resolve_left (sub_ne_zero.mpr h13)
    have hγ' : γ * (s₂ - s₃) = 0 := by linear_combination t12 - t13
    have hγ : γ = 0 := (mul_eq_zero.mp hγ').resolve_right (sub_ne_zero.mpr h23)
    have hβ : β = 0 := by linear_combination -t12 + (s₁ + s₂) * hγ
    have hα : α = 0 := by linear_combination q1 + s₁ * hβ - s₁ ^ 2 * hγ
    exact ⟨hα, hγ⟩
  · intro C hC hw hv hu
    have h0 := hC 0 0 0
    have h1 := hC 0 0 1
    refine ⟨C 1 0 0 / C 0 0 0, C 0 1 0 / C 0 0 0, C 0 0 1 / C 0 0 0, ?_⟩
    have e110 : C 1 1 0 = C 1 0 0 * C 0 1 0 / C 0 0 0 := by
      field_simp; linear_combination hw 0
    have e101 : C 1 0 1 = C 1 0 0 * C 0 0 1 / C 0 0 0 := by
      field_simp; linear_combination hv 0
    have e011 : C 0 1 1 = C 0 1 0 * C 0 0 1 / C 0 0 0 := by
      field_simp; linear_combination hu 0
    have e111 : C 1 1 1 = C 0 1 1 * C 1 0 1 / C 0 0 1 := by
      field_simp; linear_combination hw 1
    intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp <;> (try rw [e111]) <;>
      (try rw [e110]) <;> (try rw [e101]) <;> (try rw [e011]) <;> field_simp
