-- Prove2me | solution 1 for integral_predictableSeqTop_eq_neg_integral_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:02:54.075835+00:00
-- url     : https://prove2.me/submissions/dea78b88-11a3-4410-84ef-41cee47230fe

import Definitions.hex_40.hex_fc.Def_SourceProof_6e5d1d2ef39ee9019964df85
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

section Estimate

section equation5

end equation5

end Estimate


theorem solution {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι]
    [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S : ι → Ω → ℝ}
    {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕] (hS_adapted : StronglyAdapted 𝓕 S)
    (hS_int : ∀ t, Integrable (S t) P) (hstop : S ⊤ =ᵐ[P] 0) (n : ℕ) :
    ∫ ω, predictableSeqTop S 𝓕 P n ω ∂P = - ∫ ω, S ⊥ ω ∂P := by
  first
  | exact Prove2MeSourceProof.h_6e5d1d2ef39ee9019964df85
  | apply Prove2MeSourceProof.h_6e5d1d2ef39ee9019964df85 <;> assumption
