-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_direction_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:01:49.551326+00:00
-- url     : https://prove2.me/submissions/f1da81df-1ae1-4b1b-bbe6-05632aa73034

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q)
    (S : Set N.Path) (g0 : N.Path → ℝ) (κ : ℝ) (Δ Δ' : N.Flow) :
    let sys : N.Flow → Prop := fun D =>
      (∀ i : N.I, ∑ p : N.P i, D ⟨i, p⟩ = 0) ∧ (∀ ip : N.Path, ip ∉ S → D ip = 0) ∧
      (∀ (i : N.I) (p q : N.P i), (⟨i, p⟩ : N.Path) ∈ S → (⟨i, q⟩ : N.Path) ∈ S →
        ∑ r, A ⟨i, p⟩ r * D r + κ * g0 ⟨i, p⟩ = ∑ r, A ⟨i, q⟩ r * D r + κ * g0 ⟨i, q⟩)
    sys Δ → sys Δ' → Δ = Δ' := by
  intro sys h h'
  obtain ⟨c1, s1, e1⟩ := h
  obtain ⟨c2, s2, e2⟩ := h'
  by_contra hne
  set w : N.Flow := Δ - Δ' with hw
  have hw0 : w ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0)
  have hAw : ∀ ip : N.Path, ∑ r, A ip r * w r = ∑ r, A ip r * Δ r - ∑ r, A ip r * Δ' r := by
    intro ip
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [hw, Pi.sub_apply]; ring
  have hzero : ∑ p, w p * ∑ q, A p q * w q = 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hS : ∃ p₀ : N.P i, (⟨i, p₀⟩ : N.Path) ∈ S
    · obtain ⟨p₀, hp₀⟩ := hS
      have key : ∀ p : N.P i, w ⟨i, p⟩ * ∑ q, A ⟨i, p⟩ q * w q =
          w ⟨i, p⟩ * ∑ q, A ⟨i, p₀⟩ q * w q := by
        intro p
        by_cases hp : (⟨i, p⟩ : N.Path) ∈ S
        · rw [hAw, hAw]
          have a1 := e1 i p p₀ hp hp₀
          have a2 := e2 i p p₀ hp hp₀
          congr 1
          linarith
        · have : w ⟨i, p⟩ = 0 := by
            simp only [hw, Pi.sub_apply, s1 _ hp, s2 _ hp, sub_zero]
          rw [this, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun p _ => key p, ← Finset.sum_mul]
      have : ∑ p : N.P i, w ⟨i, p⟩ = 0 := by
        simp only [hw, Pi.sub_apply, Finset.sum_sub_distrib, c1 i, c2 i, sub_zero]
      rw [this, zero_mul]
    · push Not at hS
      refine Finset.sum_eq_zero fun p _ => ?_
      have : w ⟨i, p⟩ = 0 := by
        simp only [hw, Pi.sub_apply, s1 _ (hS p), s2 _ (hS p), sub_zero]
      rw [this, zero_mul]
  exact absurd hzero (hA w hw0).ne'
