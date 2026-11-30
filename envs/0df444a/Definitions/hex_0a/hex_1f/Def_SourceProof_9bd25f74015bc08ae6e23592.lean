-- Prove2me | Definitions.hex_0a.hex_1f.Def_SourceProof_9bd25f74015bc08ae6e23592
-- name    : SourceProof_9bd25f74015bc08ae6e23592
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:47:58.628482+00:00
-- url     : https://prove2.me/theorems/0a1f3614-4c3d-5f1e-9c2a-c196772c6605
-- title:
--   Source proof: measurable Set infinite Alt
-- statement:
--   This module preserves the source proof of measurable Set infinite Alt in the Cadlag Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModification.lean#L219-L230

import Definitions.hex_ab.hex_22.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F004
import Definitions.hex_e2.hex_84.Def_SourceProof_8ffa10c18e9404a9cebc3995
import Definitions.hex_2d.hex_ee.Def_SourceProof_a8571064071fb6a55f774736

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

theorem _root_.Prove2MeSourceProof.h_9bd25f74015bc08ae6e23592 (hX : IsRealQuasimartingale 𝓕 X μ)
    {T : Set ι} (hT : T.Countable) (d : ι) {q r : ℚ} (hqr : q < r) :
    MeasurableSet[𝓕 d] (infiniteAlt T d X q r) := by
  unfold ProbabilityTheory.infiniteAlt
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.biUnion ?_ fun F ↦ ?_
  · refine _root_.Prove2MeSourceProof.h_8ffa10c18e9404a9cebc3995 ?_
    exact hT.mono (by grind)
  · intro hF
    refine _root_.Prove2MeSourceProof.h_a8571064071fb6a55f774736 hX d F ?_ hqr m
    simp only [Set.subset_inter_iff, Set.mem_ofPred_eq] at hF
    intro i hi
    exact hF.2 hi

end OrderBot
end RegularitySet
end ProbabilityTheory


