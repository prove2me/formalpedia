-- Prove2me | solution 1 for SFTvsICL.lemma_d_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:08:12.00815+00:00
-- url     : https://prove2.me/submissions/776cc679-6f86-476e-8816-dd987cdb8f7f

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The errors (4.1) are never `⊥`: they are `⊤` or a real number. -/
lemma err41_cases (α : ℝ) (t : UserType) (a : Alg) (N : ℝ≥0) :
    err41 α t a N = ⊤ ∨ ∃ e : ℝ, err41 α t a N = (e : EReal) := by
  cases a with
  | ICL => exact Or.inr ⟨_, rfl⟩
  | SFT =>
    simp only [err41]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩

/-- Revealed preference: a best response at the lower per-unit cost `H₁ = p₁ + h(R₁)` demands at
least as much compute as a best response at the higher cost `H₂ = p₂ + h(R₂)`. -/
lemma demand_anti (α : ℝ) (T : Measure UserType) (RI RS p₁ p₂ : ℝ) (h : ℝ≥0 → ℝ)
    (menu : Set Alg) (hmenu : Alg.ICL ∈ menu) (R₁ R₂ : ℝ≥0) (hH : p₁ + h R₁ < p₂ + h R₂)
    (t : UserType) (x y : Action) (hx : x ∈ (game41 α T RI RS p₁ h menu).BR t R₁)
    (hy : y ∈ (game41 α T RI RS p₂ h menu).BR t R₂) :
    rates RI RS y.1 * (y.2 : ℝ) ≤ rates RI RS x.1 * (x.2 : ℝ) := by
  obtain ⟨hxm, hx⟩ := hx
  obtain ⟨hym, hy⟩ := hy
  have h1 := hx y hym
  have h2 := hy x hxm
  have h3 := hx (Alg.ICL, 0) hmenu
  have h4 := hy (Alg.ICL, 0) hmenu
  simp only [LSCG.cost, game41] at h1 h2 h3 h4
  -- both errors are finite
  have fin : ∀ z : Action, ∀ q : ℝ, err41 α t z.1 z.2 + (q : EReal) ≤
      err41 α t Alg.ICL 0 + (((rates RI RS Alg.ICL * ((0 : ℝ≥0) : ℝ) * (p₁ + h R₁)) : ℝ) : EReal) ∨
      err41 α t z.1 z.2 + (q : EReal) ≤
      err41 α t Alg.ICL 0 + (((rates RI RS Alg.ICL * ((0 : ℝ≥0) : ℝ) * (p₂ + h R₂)) : ℝ) : EReal) →
      ∃ e : ℝ, err41 α t z.1 z.2 = (e : EReal) := by
    intro z q hz
    rcases err41_cases α t z.1 z.2 with he | he
    · exfalso
      rw [he, EReal.top_add_coe] at hz
      simp only [err41, NNReal.coe_zero, mul_zero, zero_mul] at hz
      rcases hz with hz | hz <;>
      · rw [top_le_iff, ← EReal.coe_add] at hz
        exact EReal.coe_ne_top _ hz
    · exact he
  obtain ⟨ex, hex⟩ := fin x _ (Or.inl h3)
  obtain ⟨ey, hey⟩ := fin y _ (Or.inr h4)
  rw [hex, hey, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  nlinarith

end SFTvsICL

open SFTvsICL MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS p : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (hp : 0 < p) (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) :
    ∀ t ∈ S, ∀ R₁ R₂ : ℝ≥0, R₁ < R₂ →
      ∀ x₁ ∈ (game41 α T RI RS p h Set.univ).BR t R₁,
      ∀ x₂ ∈ (game41 α T RI RS p h Set.univ).BR t R₂,
        rates RI RS x₂.1 * (x₂.2 : ℝ) ≤ rates RI RS x₁.1 * (x₁.2 : ℝ) := by
  intro t _ R₁ R₂ hR x₁ hx₁ x₂ hx₂
  have hH : p + h R₁ < p + h R₂ := by have := hh.2.1 hR; linarith
  exact demand_anti α T RI RS p p h Set.univ (Set.mem_univ _) R₁ R₂ hH t x₁ x₂ hx₁ hx₂
