-- Prove2me | solution 1 for tauMesh_lt_top_subset_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:16:02.200913+00:00
-- url     : https://prove2.me/submissions/6b066976-2470-468a-90f3-e20f7d929f80

import Definitions.hex_7d.hex_8d.Def_SourceProof_edf8fdf931b2920312dccf52
import Definitions.hex_85.hex_1e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F009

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


theorem solution {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    {ω | tauMesh S 𝓕 P n b ω < (⊤ : mesh ι n)} ⊆ {ω | tauMesh S 𝓕 P n a ω < (⊤ : mesh ι n)} := by
  first
  | exact Prove2MeSourceProof.h_edf8fdf931b2920312dccf52
  | apply Prove2MeSourceProof.h_edf8fdf931b2920312dccf52 <;> assumption
