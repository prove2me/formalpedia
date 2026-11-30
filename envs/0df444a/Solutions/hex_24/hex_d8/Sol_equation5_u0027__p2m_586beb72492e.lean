-- Prove2me | solution 1 for equation5_u0027__p2m_586beb72492e
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:01:02.045701+00:00
-- url     : https://prove2.me/submissions/544bdebc-79ea-4c2f-a699-1a0357b9346c

import Definitions.hex_6d.hex_88.Def_SourceProof_586beb72492e4e97b3a703f2
import Definitions.hex_bb.hex_d2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F007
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
    {P : Measure Ω} {S : ι → Ω → ℝ} (hstop : S ⊤ =ᶠ[ae P] 0)
    (𝓕 : Filtration ι mΩ) (n : ℕ) [SigmaFiniteFiltration P 𝓕] {c : ℝ} (hc : 0 ≤ c)
    (hs : Submartingale S 𝓕 P) :
    ∫ ω in {ω | c < predictableSeqTop S 𝓕 P n ω}, predictableSeqTop S 𝓕 P n ω ∂P ≤
      ∫ ω in {ω | tauMesh S 𝓕 P n (c / 2) ω < (⊤ : mesh ι n)}, (-2) *
        stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P n (c / 2)) ω ∂P +
          ∫ ω in {ω | tauMesh S 𝓕 P n c ω < (⊤ : mesh ι n)},
            -stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P n c) ω ∂P := by
  first
  | exact Prove2MeSourceProof.h_586beb72492e4e97b3a703f2
  | apply Prove2MeSourceProof.h_586beb72492e4e97b3a703f2 <;> assumption
