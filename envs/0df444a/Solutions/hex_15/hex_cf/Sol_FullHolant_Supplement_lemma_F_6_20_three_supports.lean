-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_three_supports
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:44:55.141899+00:00
-- url     : https://prove2.me/submissions/bf12e611-d268-49f1-9d9e-01419fb6fc32

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

theorem solution {X : Type} [Fintype X] [DecidableEq X] :
    (∀ (T₀ T₁ T₂ : X → ℂ) (a₀ a₁ a₂ : ℂ), a₀ ≠ 0 → a₁ ≠ 0 → a₂ ≠ 0 →
      (∀ x, a₀ * T₀ x + a₁ * T₁ x + a₂ * T₂ x = 0) →
      (∀ x, T₀ x ≠ 0 → T₁ x ≠ 0 ∨ T₂ x ≠ 0) ∧
      (∀ x, T₁ x ≠ 0 → T₀ x ≠ 0 ∨ T₂ x ≠ 0) ∧
      (∀ x, T₂ x ≠ 0 → T₀ x ≠ 0 ∨ T₁ x ≠ 0) ∧
      ((Finset.univ.filter (fun x => T₀ x ≠ 0)) = Finset.univ.filter (fun x => T₁ x ≠ 0) →
        (Finset.univ.filter (fun x => T₂ x ≠ 0)).card =
          (Finset.univ.filter (fun x => T₀ x ≠ 0)).card →
        Finset.univ.filter (fun x => T₂ x ≠ 0) = Finset.univ.filter (fun x => T₀ x ≠ 0))) ∧
    (∀ (A B : X → ℂ) (s₀ : ℂ), (∀ x, A x - s₀ * B x = 0) →
      ∀ (s : ℂ) (x : X), A x - s * B x = (s₀ - s) * B x) := by
  refine ⟨?_, ?_⟩
  · intro T₀ T₁ T₂ a₀ a₁ a₂ h₀ h₁ h₂ hrel
    have k0 : ∀ x, T₀ x ≠ 0 → T₁ x ≠ 0 ∨ T₂ x ≠ 0 := by
      intro x hx
      by_contra hc
      push Not at hc
      have := hrel x
      rw [hc.1, hc.2, mul_zero, mul_zero, add_zero, add_zero] at this
      exact hx ((mul_eq_zero.mp this).resolve_left h₀)
    have k1 : ∀ x, T₁ x ≠ 0 → T₀ x ≠ 0 ∨ T₂ x ≠ 0 := by
      intro x hx
      by_contra hc
      push Not at hc
      have := hrel x
      rw [hc.1, hc.2, mul_zero, mul_zero, zero_add, add_zero] at this
      exact hx ((mul_eq_zero.mp this).resolve_left h₁)
    have k2 : ∀ x, T₂ x ≠ 0 → T₀ x ≠ 0 ∨ T₁ x ≠ 0 := by
      intro x hx
      by_contra hc
      push Not at hc
      have := hrel x
      rw [hc.1, hc.2, mul_zero, mul_zero, zero_add, zero_add] at this
      exact hx ((mul_eq_zero.mp this).resolve_left h₂)
    refine ⟨k0, k1, k2, ?_⟩
    intro heq hcard
    apply Finset.eq_of_subset_of_card_le _ (le_of_eq hcard.symm)
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases k2 x hx with h | h
    · exact h
    · have : x ∈ Finset.univ.filter (fun x => T₁ x ≠ 0) := by simp [h]
      rw [← heq] at this
      simpa using this
  · intro A B s₀ h s x
    linear_combination h x
