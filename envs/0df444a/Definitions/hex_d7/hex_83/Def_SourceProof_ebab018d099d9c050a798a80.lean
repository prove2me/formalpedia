-- Prove2me | Definitions.hex_d7.hex_83.Def_SourceProof_ebab018d099d9c050a798a80
-- name    : SourceProof_ebab018d099d9c050a798a80
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:06.441739+00:00
-- url     : https://prove2.me/theorems/d783df7e-1e02-5a53-9e0a-c65bd42dc71a
-- title:
--   Source proof: continuous Within At right Lim Within
-- statement:
--   This module preserves the source proof of continuous Within At right Lim Within in the Cadlag Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModification.lean#L498-L506

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Definitions.hex_39.hex_23.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModification_F002_BM8fd8dc52
import Definitions.hex_21.hex_97.Def_SourceProof_3b5ac20ccfde2f19136cd72d
import Definitions.hex_b5.hex_ca.Def_SourceProof_3fe35a38542055eee36ce69b
import Definitions.hex_30.hex_8c.Def_SourceProof_dcbe3f62ed786f14adff9754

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

end OrderBot

variable [TopologicalSpace ι] [OrderTopology ι]

end RegularitySet

/-! ### Regularity families

A regularity family for a process `X` along a set of times `T` is an antitone family of events
`R d` such that on `R d`, the path of `X` along `T` has left and right limits at all times
before `d`. The main example is `regularitySet T X` for a real process `X`.

From such a family we define the events `regularitySetRight T R d`, on which the paths are regular
up to a time slightly after `d`. These are the events used to define the modifications of `X`. -/

section RegularityFamily

variable [TopologicalSpace ι] {T : Set ι} {R : ι → Set Ω} {d : ι} {ω : Ω}

variable [OrderTopology ι]

variable {E : Type*} [TopologicalSpace E] {X : ι → Ω → E}

namespace IsRegularityFamily

variable (hR : IsRegularityFamily T X R) {y : ι}
include hR

theorem _root_.Prove2MeSourceProof.h_ebab018d099d9c050a798a80 [T3Space E] (hTd : Dense T)
    (hT : ∀ y, 𝓝[>] y = ⊥ → y ∈ T) (hω : ω ∈ regularitySetRight T R d) :
    ContinuousWithinAt (Function.rightLimWithin (X · ω) T) (Set.Ici d) d := by
  refine _root_.Prove2MeSourceProof.h_3b5ac20ccfde2f19136cd72d hTd (.of_forall hT) ?_ ?_
  · rw [Set.inter_comm]
    exact (_root_.Prove2MeSourceProof.h_dcbe3f62ed786f14adff9754 hR) hω
  · filter_upwards [_root_.Prove2MeSourceProof.h_3fe35a38542055eee36ce69b hω] with y hy
    rw [Set.inter_comm]
    exact (_root_.Prove2MeSourceProof.h_dcbe3f62ed786f14adff9754 hR) hy

end IsRegularityFamily
end RegularityFamily
end ProbabilityTheory


