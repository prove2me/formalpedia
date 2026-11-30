-- Prove2me | Definitions.hex_98.hex_2d.Def_SourceProof_61ef2a33b6eeabdc2738c441
-- name    : SourceProof_61ef2a33b6eeabdc2738c441
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:32:38.361115+00:00
-- url     : https://prove2.me/theorems/982dba4c-9497-5b97-ba0f-85fcd3d360b2
-- title:
--   Source proof: mem infinite Alt of frequently right
-- statement:
--   This module preserves the source proof of mem infinite Alt of frequently right in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L368-L378

import Definitions.hex_ab.hex_22.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F004
import Definitions.hex_28.hex_00.Def_SourceProof_b2ae58a60e5b4f409625a070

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

theorem _root_.Prove2MeSourceProof.h_61ef2a33b6eeabdc2738c441 (hxd : x < d)
    (hfa : ∃ᶠ s in 𝓝[T ∩ Set.Ioi x] x, X s ω < a)
    (hfb : ∃ᶠ s in 𝓝[T ∩ Set.Ioi x] x, b < X s ω) :
    ω ∈ infiniteAlt T d X a b := by
  simp only [ProbabilityTheory.infiniteAlt, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  intro m
  obtain ⟨F, hFmem, hFalt⟩ := _root_.Prove2MeSourceProof.h_b2ae58a60e5b4f409625a070 hxd hfa hfb m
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


