-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_elastic_demand_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:27:49.593609+00:00
-- url     : https://prove2.me/submissions/48ff1315-7cd1-420e-a76c-94b75fe698f2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_a5.hex_25.Thm_CarbonPricingTraffic_section_7_equilibrium_cost_demand_monotone

open CarbonPricingTraffic in
theorem solution (N : Inst) (c : N.Flow → N.Flow)
    (hmon : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) →
      0 ≤ ∑ ip, (c x ip - c y ip) * (x ip - y ip))
    (D : N.I → ℝ → ℝ) (hD : ∀ i, StrictAnti (D i))
    (d₁ d₂ : N.I → ℝ) (h₁ : ∀ i, 0 < d₁ i) (h₂ : ∀ i, 0 < d₂ i) :
    let N₁ : Inst := { N with d := d₁, d_pos := h₁ }
    let N₂ : Inst := { N with d := d₂, d_pos := h₂ }
    let π : N.Flow → N.I → ℝ := fun z i => Finset.univ.inf' Finset.univ_nonempty
      (fun p : N.P i => c z ⟨i, p⟩)
    ∀ x y : N.Flow, N₁.IsWardrop c x → N₂.IsWardrop c y →
      (∀ i, d₁ i = D i (π x i)) → (∀ i, d₂ i = D i (π y i)) →
      (∀ i, π x i = π y i) ∧ (∀ i, d₁ i = d₂ i) := by
  intro N₁ N₂ π x y hx hy hdx hdy
  have hH := (section_7_equilibrium_cost_demand_monotone N₁ c hmon d₂ h₂ x y hx hy).1
  have hterm : ∀ i, (π y i - π x i) * (d₂ i - d₁ i) ≤ 0 := by
    intro i
    rw [hdx i, hdy i]
    rcases le_total (π x i) (π y i) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (by linarith [(hD i).antitone h])
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith [(hD i).antitone h])
  have hzero : ∀ i, (π y i - π x i) * (d₂ i - d₁ i) = 0 := by
    have hsum : ∑ i, (π y i - π x i) * (d₂ i - d₁ i) = 0 :=
      le_antisymm (Finset.sum_nonpos fun i _ => hterm i) hH
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hterm i)).1 hsum i (Finset.mem_univ i)
  have hπ : ∀ i, π x i = π y i := by
    intro i
    rcases mul_eq_zero.1 (hzero i) with h | h
    · linarith
    · rw [hdx i, hdy i] at h
      exact ((hD i).injective (by linarith)).symm
  exact ⟨hπ, fun i => by rw [hdx i, hdy i, hπ i]⟩
