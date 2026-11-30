-- Prove2me | Definitions.hex_53.hex_5c.Def_SourceProof_903eaf40ceb02a50e8a6528a
-- name    : SourceProof_903eaf40ceb02a50e8a6528a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:32:26.841832+00:00
-- url     : https://prove2.me/theorems/535cb667-c0b9-4b77-9276-3fc578030f42
-- title:
--   Source proof: exists std Simplex of mem convex Tail reindexed
-- statement:
--   This module preserves the source proof of exists std Simplex of mem convex Tail reindexed in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L172-L195

import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000
import Definitions.hex_d1.hex_c8.Def_SourceProof_dff54bba197203b4836dacbd

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/

@[expose] public section

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

theorem _root_.Prove2MeSourceProof.h_903eaf40ceb02a50e8a6528a {x g : ℕ → E} (hg : g ∈ convexTail x) (n : ℕ) :
  ∃ w : StdSimplex ℝ ℕ, g n = w.weights.sum (fun i wi ↦ wi • x i) ∧ ∀ m < n, w.weights m = 0 := by
  obtain ⟨w₀, hw₀⟩ := _root_.Prove2MeSourceProof.h_dff54bba197203b4836dacbd (hg n)
  let weights := Finsupp.embDomain ⟨fun i ↦ n + i, add_right_injective n⟩ w₀.weights
  have nonneg (i : ℕ) : 0 ≤ weights i := by
    unfold weights
    simp only [Finsupp.embDomain_apply, Function.Embedding.coeFn_mk]
    split_ifs
    · exact (w₀.nonneg _)
    · simp
  have zero_lt (m : ℕ) (hm : m < n) : weights m = 0 := by
    rw [Finsupp.embDomain_apply]
    split_ifs with h
    · exfalso
      rcases h with ⟨i, hi⟩
      have hnm : n ≤ m := by
        rw [← hi]
        exact Nat.le_add_right n i
      exact (Nat.not_le_of_lt hm hnm).elim
    · rfl
  use ⟨weights, nonneg, by grind [Finsupp.sum_embDomain]⟩
  refine ⟨?_, zero_lt⟩
  rw [Finsupp.sum_embDomain]
  simpa
end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

-- todo: check measurability hypothesis/conclusion


