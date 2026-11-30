-- Prove2me | solution 1 for stoppedValue_tauMeshLift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:12:23.548536+00:00
-- url     : https://prove2.me/submissions/962005a0-9cd9-4497-b2ce-50c45698a625

import Definitions.hex_c3.hex_26.Def_SourceProof_3e9edd6466029d4b4a22cbb0
import Definitions.hex_ba.hex_00.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F010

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

section Estimate

section equation5

end equation5

end Estimate

theorem solution {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) (c : ℝ) :
    stoppedValue S (tauMeshLift S 𝓕 P n c) =
      stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P n c) := by
  first
  | exact Prove2MeSourceProof.h_3e9edd6466029d4b4a22cbb0
  | apply Prove2MeSourceProof.h_3e9edd6466029d4b4a22cbb0 <;> assumption
