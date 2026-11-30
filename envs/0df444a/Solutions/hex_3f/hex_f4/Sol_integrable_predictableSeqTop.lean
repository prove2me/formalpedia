-- Prove2me | solution 1 for integrable_predictableSeqTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:02:47.080612+00:00
-- url     : https://prove2.me/submissions/9fe7b4d5-825f-4ef7-82ac-fa955c483ced

import Definitions.hex_9b.hex_fd.Def_SourceProof_dab66f02017ba51c0054d3a6
import Definitions.hex_bb.hex_d2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F007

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


theorem solution {ι Ω E : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) :
    Integrable (predictableSeqTop S 𝓕 P n) P := by
  first
  | exact Prove2MeSourceProof.h_dab66f02017ba51c0054d3a6
  | apply Prove2MeSourceProof.h_dab66f02017ba51c0054d3a6 <;> assumption
