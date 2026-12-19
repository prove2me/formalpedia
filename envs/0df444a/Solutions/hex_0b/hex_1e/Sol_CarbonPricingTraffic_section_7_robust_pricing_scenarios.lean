-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_pricing_scenarios
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:01:23.53647+00:00
-- url     : https://prove2.me/submissions/ec09ec98-e736-44b9-bf07-2402bf15d186

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_be.hex_a4.Thm_CarbonPricingTraffic_section_7_robust_pricing

open CarbonPricingTraffic in
theorem solution {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (hτ : ∀ s, ContinuousOn (τ s) (N s).feasible)
    (hmon : ∀ s, ∀ x ∈ (N s).feasible, ∀ y ∈ (N s).feasible,
      0 ≤ ∑ ip, (τ s x ip - τ s y ip) * (x ip - y ip))
    (g : ∀ s, (N s).Path → ℝ) (hg : ∀ s ip, 0 ≤ g s ip) (B : S → ℝ)
    (hB : ∀ s, ∃ y ∈ (N s).feasible, (N s).G1 (g s) y < B s) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ s : S,
      ((N s).WE1 (τ s) (g s) t).Nonempty ∧ ∀ x ∈ (N s).WE1 (τ s) (g s) t, (N s).G1 (g s) x ≤ B s := by
  have h : ∀ s, ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      ((N s).WE1 (τ s) (g s) t).Nonempty ∧ ∀ x ∈ (N s).WE1 (τ s) (g s) t, (N s).G1 (g s) x ≤ B s := by
    intro s
    obtain ⟨t₀, ht₀, H⟩ := section_7_robust_pricing (N s) (S := Unit) (fun _ => τ s)
      (fun _ => hτ s) (fun _ => hmon s) (fun _ => g s) (fun _ => hg s) (B s) (fun _ => hB s)
    exact ⟨t₀, ht₀, fun t ht => H t ht ()⟩
  choose T hT0 hT using h
  refine ⟨∑ s, T s, Finset.sum_nonneg fun s _ => hT0 s, fun t ht s => hT s t ?_⟩
  exact (Finset.single_le_sum (fun s _ => hT0 s) (Finset.mem_univ s)).trans ht
