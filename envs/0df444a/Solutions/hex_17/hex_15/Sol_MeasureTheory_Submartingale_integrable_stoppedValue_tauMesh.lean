-- Prove2me | solution 1 for MeasureTheory.Submartingale.integrable_stoppedValue_tauMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:05:51.139444+00:00
-- url     : https://prove2.me/submissions/d5cd1399-a4fd-40eb-af88-e1f912fffb37

import Definitions.hex_b6.hex_7e.Def_SourceProof_bfbc38d42c9e3e282f98ea1c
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


theorem solution {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} (hs : Submartingale S 𝓕 P) (n : ℕ)
    (c : ℝ) :
    Integrable (stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P n c)) P := by
  first
  | exact Prove2MeSourceProof.h_bfbc38d42c9e3e282f98ea1c
  | apply Prove2MeSourceProof.h_bfbc38d42c9e3e282f98ea1c <;> assumption
