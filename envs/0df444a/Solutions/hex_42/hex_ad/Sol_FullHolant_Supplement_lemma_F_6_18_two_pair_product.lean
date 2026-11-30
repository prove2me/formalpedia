-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_18_two_pair_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:17:28.552168+00:00
-- url     : https://prove2.me/submissions/01c6a985-00ba-412d-a3bb-a34651efc593

import Mathlib

set_option autoImplicit false

theorem solution (T : (Fin 4 → Bool) → ℂ) :
    (∃ p₀ p₁ r₀ r₁ : ℂ, p₀ ≠ 0 ∧ p₁ ≠ 0 ∧ r₀ ≠ 0 ∧ r₁ ≠ 0 ∧ ∀ x : Fin 4 → Bool,
      T x = (if x 0 = x 1 then (if x 0 then p₁ else p₀) else 0) *
        (if x 2 = x 3 then (if x 2 then r₁ else r₀) else 0)) ↔
    ((∀ x : Fin 4 → Bool, T x ≠ 0 → x 0 = x 1 ∧ x 2 = x 3) ∧
      T ![false, false, false, false] ≠ 0 ∧ T ![true, true, true, true] ≠ 0 ∧
      T ![true, true, false, false] ≠ 0 ∧ T ![false, false, true, true] ≠ 0 ∧
      T ![false, false, false, false] * T ![true, true, true, true] =
        T ![true, true, false, false] * T ![false, false, true, true]) := by
  constructor
  · rintro ⟨p₀, p₁, r₀, r₁, hp₀, hp₁, hr₀, hr₁, hT⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hT x] at hx
      by_contra h
      apply hx
      rcases not_and_or.mp h with h | h
      · rw [if_neg h, zero_mul]
      · rw [if_neg h, mul_zero]
    · rw [hT]; simp [hp₀, hr₀]
    · rw [hT]; simp [hp₁, hr₁]
    · rw [hT]; simp [hp₁, hr₀]
    · rw [hT]; simp [hp₀, hr₁]
    · rw [hT, hT, hT, hT]; simp; ring
  · rintro ⟨hsupp, h0, h1, h2, h3, hrel⟩
    refine ⟨T ![false, false, false, false], T ![true, true, false, false], 1,
      T ![false, false, true, true] / T ![false, false, false, false], h0, h2, one_ne_zero,
      div_ne_zero h3 h0, ?_⟩
    intro x
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Bool, x = ![a, b, c, d] :=
      ⟨x 0, x 1, x 2, x 3, by ext i; fin_cases i <;> rfl⟩
    have hz : ∀ y : Fin 4 → Bool, ¬ (y 0 = y 1 ∧ y 2 = y 3) → T y = 0 := by
      intro y hy
      by_contra h
      exact hy (hsupp y h)
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | (rw [hz] <;> simp <;> done)
      | (simp; done)
      | (simp; field_simp; done)
      | (simp; field_simp; linear_combination hrel)
