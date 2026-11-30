-- Prove2me | solution 1 for stronglyAdapted_predictablePart_u0027__p2m_b3af24b2ad8a
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:15:45.076742+00:00
-- url     : https://prove2.me/submissions/50dfc773-5c7e-485d-b07d-0df81aa6095f

import Definitions.hex_b6.hex_f2.Def_SourceProof_b3af24b2ad8af3450f3336cf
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


theorem solution {ι Ω E : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    StronglyAdapted 𝓕 (fun t ω ↦ predictablePart S 𝓕 P (succ t) ω) := by
  first
  | exact Prove2MeSourceProof.h_b3af24b2ad8af3450f3336cf
  | apply Prove2MeSourceProof.h_b3af24b2ad8af3450f3336cf <;> assumption
