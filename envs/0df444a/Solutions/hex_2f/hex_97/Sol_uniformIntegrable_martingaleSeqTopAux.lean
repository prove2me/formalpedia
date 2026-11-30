-- Prove2me | solution 1 for uniformIntegrable_martingaleSeqTopAux
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:16:27.678098+00:00
-- url     : https://prove2.me/submissions/2845e0db-b41b-4c38-a657-426286a5275c

import Definitions.hex_9d.hex_47.Def_SourceProof_2459641ca441a38bea768db4
import Definitions.hex_ca.hex_f7.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F008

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


theorem solution {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ}
    {𝓕 : Filtration ι mΩ} (hs : Submartingale S 𝓕 P)
    (hd : UniformIntegrable (fun (τ : {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ (∀ ω, T ω ≠ ⊤) ∧
      (Set.range T).Countable}) ↦ stoppedValue S τ.1) 1 P) (hstop : S ⊤ =ᵐ[P] 0) :
    UniformIntegrable (martingaleSeqTop S 𝓕 P) 1 P := by
  first
  | exact Prove2MeSourceProof.h_2459641ca441a38bea768db4
  | apply Prove2MeSourceProof.h_2459641ca441a38bea768db4 <;> assumption
