-- Prove2me | solution 1 for BOLDSelect.Balance.normal_balance_solution_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:03:16.628604+00:00
-- url     : https://prove2.me/submissions/94e36601-6722-4d07-a6ea-2b3a617b6a03

import Mathlib
import Theorems.hex_e7.hex_d8.Thm_BOLDSelect_Balance_normal_balance_conditions_optimal

open Finset

namespace BOLDSelect.Balance

lemma opt5_aux {M : ℕ} (s α β : Fin M → ℝ) (xstar x0 : Fin M) (hx0 : x0 ≠ xstar)
    (hs : ∀ x, 0 < s x) (hα : ∀ x, 0 < α x) (hβ : ∀ x, 0 < β x)
    (h7α : α xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, α x ^ 2 / s x)
    (h7β : β xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, β x ^ 2 / s x)
    (hrel : ∀ y, y ≠ xstar → s xstar / α xstar + s y / α y = s xstar / β xstar + s y / β y)
    (hlt : α xstar < β xstar) : False := by
  have hsx := hs xstar
  have ha := hα xstar
  -- every suboptimal `β y` is smaller than `α y`
  have hc : s xstar / β xstar < s xstar / α xstar := div_lt_div_of_pos_left hsx ha hlt
  have hy : ∀ y ∈ univ.erase xstar, β y ^ 2 / s y < α y ^ 2 / s y := fun y hy => by
    have hy' := ne_of_mem_erase hy
    have h1 := hrel y hy'
    have hsy := hs y
    have hay := hα y
    have hby := hβ y
    have h2 : s y / α y < s y / β y := by linarith
    have h3 : β y < α y := by
      by_contra h
      push Not at h
      have := div_le_div_of_nonneg_left hsy.le hay h
      linarith
    apply div_lt_div_of_pos_right _ hsy
    exact pow_lt_pow_left₀ h3 hby.le (by norm_num)
  have hsum : ∑ x ∈ univ.erase xstar, β x ^ 2 / s x < ∑ x ∈ univ.erase xstar, α x ^ 2 / s x :=
    sum_lt_sum_of_nonempty ⟨x0, mem_erase.2 ⟨hx0, mem_univ _⟩⟩ hy
  rw [← h7α, ← h7β] at hsum
  have : β xstar ^ 2 < α xstar ^ 2 := (div_lt_div_iff_of_pos_right hsx).1 hsum
  have := hβ xstar
  nlinarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (μ s α β : Fin M → ℝ) (xstar : Fin M)
    (hs : ∀ x, 0 < s x) (hμ : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (h7α : α xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, α x ^ 2 / s x)
    (h8α : ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / (s xstar / α xstar + s x / α x) =
      (μ y - μ xstar) ^ 2 / (s xstar / α xstar + s y / α y))
    (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (h7β : β xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, β x ^ 2 / s x)
    (h8β : ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / (s xstar / β xstar + s x / β x) =
      (μ y - μ xstar) ^ 2 / (s xstar / β xstar + s y / β y)) :
    α = β := by
  by_cases hne : ∃ x0, x0 ≠ xstar
  swap
  · -- only one alternative
    push Not at hne
    have hα' : α xstar = 1 := by
      rw [← hα1, ← add_sum_erase univ α (mem_univ xstar)]
      rw [sum_eq_zero (fun y hy => absurd (hne y) (ne_of_mem_erase hy)), add_zero]
    have hβ' : β xstar = 1 := by
      rw [← hβ1, ← add_sum_erase univ β (mem_univ xstar)]
      rw [sum_eq_zero (fun y hy => absurd (hne y) (ne_of_mem_erase hy)), add_zero]
    funext y; rw [hne y, hα', hβ']
  obtain ⟨x0, hx0⟩ := hne
  have hd : ∀ y, y ≠ xstar → 0 < (μ y - μ xstar) ^ 2 := fun y hy => by
    have := hμ y hy; nlinarith
  obtain ⟨G, hG⟩ : ∃ G : (Fin M → ℝ) → Fin M → ℝ, ∀ γ y,
      G γ y = (μ y - μ xstar) ^ 2 / (s xstar / γ xstar + s y / γ y) := ⟨_, fun _ _ => rfl⟩
  have hden : ∀ γ : Fin M → ℝ, (∀ x, 0 < γ x) → ∀ y, 0 < s xstar / γ xstar + s y / γ y :=
    fun γ hγ y => by have := hs xstar; have := hs y; have := hγ xstar; have := hγ y; positivity
  have half : ∀ a b : ℝ, a / (2 * b) = a / b / 2 := fun a b => by rw [div_div, mul_comm]
  -- the balanced values agree
  have hle : ∀ (γ δ : Fin M → ℝ), (∀ x, 0 < γ x) → ∑ x, γ x = 1 →
      γ xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, γ x ^ 2 / s x →
      (∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / (s xstar / γ xstar + s x / γ x) =
        (μ y - μ xstar) ^ 2 / (s xstar / γ xstar + s y / γ y)) →
      (∀ x, 0 < δ x) → ∑ x, δ x = 1 →
      (∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / (s xstar / δ xstar + s x / δ x) =
        (μ y - μ xstar) ^ 2 / (s xstar / δ xstar + s y / δ y)) →
      G δ x0 ≤ G γ x0 := by
    intro γ δ hγ hγ1 h7 h8 hδ hδ1 h8δ
    obtain ⟨y, hy, hyle⟩ := normal_balance_conditions_optimal μ s γ xstar hs hμ hγ hγ1 h7 h8
      δ hδ hδ1 x0 hx0
    rw [half, half] at hyle
    have hyle' := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).1 hyle
    rw [hG, hG, h8δ x0 y hx0 hy]
    exact hyle'
  have hteq : G α x0 = G β x0 :=
    le_antisymm (hle β α hβ hβ1 h7β h8β hα hα1 h8α) (hle α β hα hα1 h7α h8α hβ hβ1 h8β)
  -- hence the denominators agree for every suboptimal alternative
  have hrel : ∀ y, y ≠ xstar →
      s xstar / α xstar + s y / α y = s xstar / β xstar + s y / β y := fun y hy => by
    have e1 : G α y = G β y := by
      rw [hG, hG, h8α y x0 hy hx0, h8β y x0 hy hx0, ← hG, ← hG, hteq]
    rw [hG, hG] at e1
    have h1 := hden α hα y
    have h2 := hden β hβ y
    rw [div_eq_div_iff h1.ne' h2.ne'] at e1
    have := hd y hy
    have := mul_left_cancel₀ this.ne' e1
    linarith
  rcases lt_trichotomy (α xstar) (β xstar) with h | h | h
  · exact (opt5_aux s α β xstar x0 hx0 hs hα hβ h7α h7β hrel h).elim
  · funext y
    by_cases hy : y = xstar
    · rw [hy, h]
    · have h1 := hrel y hy
      rw [h] at h1
      have h2 : s y / α y = s y / β y := by linarith
      have hsy := (hs y).ne'
      have hay := (hα y).ne'
      have hby := (hβ y).ne'
      rw [div_eq_div_iff hay hby] at h2
      exact (mul_left_cancel₀ hsy h2).symm
  · exact (opt5_aux s β α xstar x0 hx0 hs hβ hα h7β h7α
      (fun y hy => (hrel y hy).symm) h).elim
