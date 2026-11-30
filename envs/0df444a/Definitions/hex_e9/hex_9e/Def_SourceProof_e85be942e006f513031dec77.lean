-- Prove2me | Definitions.hex_e9.hex_9e.Def_SourceProof_e85be942e006f513031dec77
-- name    : SourceProof_e85be942e006f513031dec77
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:39:48.535348+00:00
-- url     : https://prove2.me/theorems/e99e02eb-7a62-48c4-88ee-293738d5d4be
-- title:
--   Source proof: mem infinite Alt of frequently left
-- statement:
--   This module preserves the source proof of mem infinite Alt of frequently left in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L422-L432

import Definitions.hex_ab.hex_22.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F004
import Definitions.hex_a2.hex_ca.Def_SourceProof_508ec77fff0a932e6d7b0fe7

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran, Rémy Degenne
-/

/-! # Maximal inequality for real quasimartingales -/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {i : ι}

section Bridge

variable {F : Finset ι} {t : ι} {k l : ℕ}

end Bridge

/-! ### Upcrossing and alternation bounds along finite time sets -/

section UpcrossingBound

variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}

end UpcrossingBound

/-! ### Selection of alternating tuples from frequent oscillation -/

section Selection

variable [TopologicalSpace ι] [OrderTopology ι]

variable {T : Set ι} {x d : ι} {a b : ℝ} {ω : Ω}

theorem _root_.Prove2MeSourceProof.h_e85be942e006f513031dec77 (hxd : x ≤ d)
    (hfa : ∃ᶠ s in 𝓝[T ∩ Set.Iio x] x, X s ω < a)
    (hfb : ∃ᶠ s in 𝓝[T ∩ Set.Iio x] x, b < X s ω) :
    ω ∈ infiniteAlt T d X a b := by
  simp only [ProbabilityTheory.infiniteAlt, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  intro m
  obtain ⟨F, hFmem, hFalt⟩ := _root_.Prove2MeSourceProof.h_508ec77fff0a932e6d7b0fe7 hfa hfb m
  refine ⟨F, ?_, hFalt⟩
  simp only [Set.subset_inter_iff] at hFmem ⊢
  refine ⟨hFmem.1, hFmem.2.trans ?_⟩
  grind
end Selection

/-! ### Maximal inequality along finite time sets -/

section Maximal

variable {t : ι} {F : Finset ι} {lam : ℝ}

-- todo name

end Maximal

/-! ## Maximal inequality for countable sets -/

section CountableEvents

variable {T : Set ι} {t : ι} {a b lam : ℝ} {m : ℕ}

variable [OrderBot ι]

end CountableEvents

end ProbabilityTheory


