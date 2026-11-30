-- Prove2me | Definitions.hex_cf.hex_cd.Def_SourceProof_0acad0c9470fbe600944efd1
-- name    : SourceProof_0acad0c9470fbe600944efd1
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:51:03.193972+00:00
-- url     : https://prove2.me/theorems/cfcd324b-d5e6-4af1-930d-f8aebd3bf2ed
-- title:
--   Source proof: measurable Set regularity Set Right
-- statement:
--   This module preserves the source proof of measurable Set regularity Set Right in the Cadlag Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModification.lean#L411-L425

import Definitions.hex_da.hex_3e.Def_SourceProof_08230425c830a77f5a8ada04
import Definitions.hex_f4.hex_c5.Def_SourceProof_2cc03394ace7a788e0bff427
import Definitions.hex_0f.hex_1d.Def_SourceProof_9fff87afc0ebd5a4c56850ac
import Definitions.hex_9e.hex_42.Def_SourceProof_aa809d4c44ee5607a4af1f85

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

theorem _root_.Prove2MeSourceProof.h_0acad0c9470fbe600944efd1 [𝓕.IsRightContinuous] (hR : Antitone R)
    (hRm : ∀ d, MeasurableSet[𝓕 d] (R d)) (hT : T.Countable) (hTd : Dense T) (d : ι) :
    MeasurableSet[𝓕 d] (regularitySetRight T R d) := by
  -- if `d` is isolated on the right, the set is `R d`
  rcases (𝓝[>] d).eq_or_neBot with hd | hd
  · rw [_root_.Prove2MeSourceProof.h_aa809d4c44ee5607a4af1f85 hR hd]
    exact hRm d
  refine _root_.Prove2MeSourceProof.h_2cc03394ace7a788e0bff427 fun s hs ↦ ?_
  rw [_root_.Prove2MeSourceProof.h_08230425c830a77f5a8ada04 hR hs]
  swap
  · intro u hu
    obtain ⟨z, hz1, hz2, hz3⟩ := (_root_.Prove2MeSourceProof.h_9fff87afc0ebd5a4c56850ac (hs := hTd)) hu
    exact ⟨z, hz1, hz2, hz3.le⟩
  refine MeasurableSet.biUnion (hT.mono Set.inter_subset_left) fun t ht ↦ ?_
  exact 𝓕.mono ht.2.2 _ (hRm t)

end RegularityFamily
end ProbabilityTheory


