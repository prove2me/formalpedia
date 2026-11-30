-- Prove2me | solution 1 for predictablePart_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:36:23.725568+00:00
-- url     : https://prove2.me/submissions/49b8559c-261d-4711-9730-c02d7b955fd4

import Definitions.hex_fd.hex_4f.Def_SourceProof_7c2f1aa20e5ecbfbcae78239
import Definitions.hex_ef.hex_b4.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F005

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

theorem solution {ι Ω E : Type*} [Preorder ι] [LocallyFiniteOrder ι] [OrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    predictablePart S 𝓕 P ⊥ = 0 := by
  first
  | exact Prove2MeSourceProof.h_7c2f1aa20e5ecbfbcae78239
  | apply Prove2MeSourceProof.h_7c2f1aa20e5ecbfbcae78239 <;> assumption
