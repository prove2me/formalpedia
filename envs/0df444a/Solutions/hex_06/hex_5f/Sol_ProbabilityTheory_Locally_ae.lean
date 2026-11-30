-- Prove2me | solution 1 for ProbabilityTheory.Locally.ae
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:25:14.35537+00:00
-- url     : https://prove2.me/submissions/ce40fa80-9571-49d5-a3a4-06e34a309cfe

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000


/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Kexing Ying
-/

open MeasureTheory Filter
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section LinearOrder

variable [Zero E] [TopologicalSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

end LinearOrder

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [Zero E] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}
theorem solution (p : (ι → E) → ι → Prop)
    (hp_congr : ∀ X Y i, (∃ k, i < k ∧ ∀ j < k, X j = Y j) → (p X i ↔ p Y i))
    (hX : Locally (fun X ↦ ∀ ω i, p (X · ω) i) 𝓕 X P) :
    ∀ᵐ ω ∂P, ∀ i, p (X · ω) i := by
  obtain ⟨τ, hτ⟩ := hX
  filter_upwards [hτ.1.tendsto_top] with ω hω i
  simp only [tendsto_atTop_nhds] at hω
  obtain ⟨N, hN⟩ := hω (Set.Ioi i) (by simp) isOpen_Ioi
  have hNi := hN N (le_refl N)
  have hτ_ne_bot : τ N ω ≠ ⊥ := by
    intro h_eq
    simp [h_eq] at hNi
  have h := hτ.2 N ω i
  by_cases hτ_top : τ N ω = ⊤
  · simpa [stoppedProcess, hτ_top] using h
  simp only [stoppedProcess, Set.mem_ofPred_eq, Ne.bot_lt hτ_ne_bot, Set.indicator_of_mem] at h
  refine (hp_congr _ _ i ?_).mp h
  simp only [Set.mem_Ioi] at hNi
  have hNi' : i < (τ N ω).untopA := by rwa [WithTop.lt_untopA_iff hτ_top]
  refine ⟨(τ N ω).untopA, hNi', fun j hj ↦ ?_⟩
  rw [min_eq_left]
  · simp
  · rw [WithTop.lt_untopA_iff hτ_top] at hj
    exact hj.le
