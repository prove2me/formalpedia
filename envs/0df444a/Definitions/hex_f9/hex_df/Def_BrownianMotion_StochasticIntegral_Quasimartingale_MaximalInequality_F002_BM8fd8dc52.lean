-- Prove2me | Definitions.hex_f9.hex_df.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F002_BM8fd8dc52
-- name    : BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F002_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:57:31.840258+00:00
-- url     : https://prove2.me/theorems/f9dfb44e-96f1-4ce8-8a4f-5373b0e1bd87
-- title:
--   BrownianMotion definitions: Maximal Inequality
-- statement:
--   This module preserves the definitions and supporting declarations in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L159-L168

import Definitions.hex_da.hex_1b.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F000_BM8fd8dc52
import Definitions.hex_c0.hex_c2.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F001_BM8fd8dc52
import Definitions.hex_37.hex_50.Def_SourceProof_a5192821cf55d6ffddf3ace8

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

/-- An elementary predictable set representing upcrossings within a given interval. -/
noncomputable
def upcrossingWithinPredSet [OrderBot ι] (a b : ℝ) (F : Finset ι) (hF : ∀ s ∈ F, s ≤ t)
    (hX : StronglyAdapted 𝓕 X) :
    ElementaryPredictableSet 𝓕 :=
  letI f : ℕ → Ω → ℝ := fun k ω ↦ X (finIdx F t k) ω
  haveI hadapt : StronglyAdapted (𝓕.indexComap (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF)) f :=
    fun j ↦ hX (finIdx F t j)
  elemPredSetOfSeq (W := upcrossingStrat a b f #F) (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF) #F
    fun k _ ↦ (hadapt.upcrossingStrat k).measurable
end UpcrossingBound

/-! ### Selection of alternating tuples from frequent oscillation -/

section Selection

variable [TopologicalSpace ι] [OrderTopology ι]

variable {T : Set ι} {x d : ι} {a b : ℝ} {ω : Ω}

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


