-- Prove2me | Definitions.hex_58.hex_d3.Def_SourceProof_0cac936fb31b4f93b7bfa6c5
-- name    : SourceProof_0cac936fb31b4f93b7bfa6c5
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:33:02.732965+00:00
-- url     : https://prove2.me/theorems/58d37ebb-8e7f-5015-b6e3-2a03f014cbdb
-- title:
--   Source proof: ae mem all regularity Set
-- statement:
--   This module preserves the source proof of ae mem all regularity Set in the Cadlag Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModification.lean#L175-L179

import Definitions.hex_cf.hex_07.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModification_F000_BM8fd8dc52
import Definitions.hex_02.hex_48.Def_SourceProof_652378a9856f354695a09175
import Definitions.hex_1a.hex_14.Def_SourceProof_b1f7ec7a82e613bfe7086bd3

/-
Copyright (c) 2026 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Rohit Manokaran, Rémy Degenne
-/

/-! # Cadlag modification of quasimartingales

We build right-continuous and càdlàg modifications of real quasimartingales.

The construction is done in two steps. First, for a process `X` and an antitone family of events
`R d` on which the paths of `X` along a countable dense set of times have left and right limits
before `d` (`IsRegularityFamily`), we define processes `rightContModifOf R X` and
`cadlagModifOf R X` from the right limits of `X`, and we prove their regularity and measurability
properties. That part applies to processes with values in a normed group.
Then, for a real quasimartingale `X`, the events `regularitySet T X d`, defined with the upcrossings
of `X`, are almost sure and give the modifications `rightContModifReal X` and `cadlagModifReal X`.

See the file `CadlagModificationBanach` for martingales with values in a Banach space. -/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

section UniformIntegrableAux

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

end UniformIntegrableAux

namespace ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}

section RegularitySet

variable {X : ι → Ω → ℝ}

section OrderBot

variable [OrderBot ι]

theorem _root_.Prove2MeSourceProof.h_0cac936fb31b4f93b7bfa6c5 [IsFiniteMeasure μ] (hX : IsRealQuasimartingale 𝓕 X μ)
    {T T' : Set ι} (hT : T.Countable) (hT' : T'.Countable) :
    ∀ᵐ ω ∂μ, ∀ d ∈ T', ω ∈ regularitySet T X d := by
  filter_upwards [_root_.Prove2MeSourceProof.h_b1f7ec7a82e613bfe7086bd3 hX hT hT', _root_.Prove2MeSourceProof.h_652378a9856f354695a09175 hX hT hT'] with ω hω1 hω2 d hdT
  exact ⟨fun q r hqr ↦ hω1 d hdT q r (mod_cast hqr), hω2 d hdT⟩

end OrderBot
end RegularitySet
end ProbabilityTheory


