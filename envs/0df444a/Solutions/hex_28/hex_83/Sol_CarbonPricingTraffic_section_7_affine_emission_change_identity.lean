-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_emission_change_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:18:11.14992+00:00
-- url     : https://prove2.me/submissions/a8b1bd27-5d15-458c-93d6-2f9741e39231

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_f0.hex_77.Thm_CarbonPricingTraffic_section_7_affine_direction_system

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (x₁ x₂ : N.Flow) (l₁ l₂ : ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    x₁ ∈ N.WE1 τ g0 l₁ → x₂ ∈ N.WE1 τ g0 l₂ →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c l₂ x₂ ip ≤ c l₂ x₂ ⟨ip.1, q⟩)) →
    (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) =
      -∑ p, (x₂ p - x₁ p) * ∑ q, A p q * (x₂ q - x₁ q) := by
  intro τ c hx₁ hx₂ hS
  obtain ⟨hcons, hoff, heq⟩ :=
    section_7_affine_direction_system N A b g0 x₁ x₂ l₁ l₂ hx₁ hx₂ hS
  set Δ : N.Flow := fun p => x₂ p - x₁ p with hΔ
  -- the key orthogonality: ∑ Δ_p ((AΔ)_p + κ g_p) = 0
  have hzero : ∑ p, Δ p * (∑ q, A p q * Δ q + (l₂ - l₁) * g0 p) = 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hT : ∃ p₀ : N.P i, ∀ r : N.P i, c l₁ x₁ ⟨i, p₀⟩ ≤ c l₁ x₁ ⟨i, r⟩
    · obtain ⟨p₀, hp₀⟩ := hT
      have key : ∀ p : N.P i,
          Δ ⟨i, p⟩ * (∑ q, A ⟨i, p⟩ q * Δ q + (l₂ - l₁) * g0 ⟨i, p⟩) =
            Δ ⟨i, p⟩ * (∑ q, A ⟨i, p₀⟩ q * Δ q + (l₂ - l₁) * g0 ⟨i, p₀⟩) := by
        intro p
        by_cases hp : ∀ r : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, r⟩
        · rw [heq i p p₀ hp hp₀]
        · obtain ⟨h1, h2⟩ := hoff ⟨i, p⟩ hp
          have : Δ ⟨i, p⟩ = 0 := by simp only [hΔ, h1, h2, sub_zero]
          rw [this, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun p _ => key p, ← Finset.sum_mul, hcons i, zero_mul]
    · push Not at hT
      refine Finset.sum_eq_zero fun p _ => ?_
      have hnt : ¬ ∀ r : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, r⟩ := by
        intro h
        obtain ⟨r, hr⟩ := hT p
        exact absurd (h r) (not_le.2 hr)
      obtain ⟨h1, h2⟩ := hoff ⟨i, p⟩ hnt
      have : Δ ⟨i, p⟩ = 0 := by simp only [hΔ, h1, h2, sub_zero]
      rw [this, zero_mul]
  have hG : N.G1 g0 x₂ - N.G1 g0 x₁ = ∑ p, Δ p * g0 p := by
    simp only [Inst.G1, hΔ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hsplit : ∑ p, Δ p * (∑ q, A p q * Δ q + (l₂ - l₁) * g0 p) =
      ∑ p, Δ p * ∑ q, A p q * Δ q + (l₂ - l₁) * ∑ p, Δ p * g0 p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hG]
  have : ∑ p, (x₂ p - x₁ p) * ∑ q, A p q * (x₂ q - x₁ q) = ∑ p, Δ p * ∑ q, A p q * Δ q := rfl
  rw [this]
  linarith
