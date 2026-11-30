-- Prove2me | solution 1 for weights_sum_predictableSeqStep_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:17:17.255072+00:00
-- url     : https://prove2.me/submissions/0f6d2b78-0fa2-471b-a754-5c7a36465010

import Definitions.hex_7a.hex_4b.Def_SourceProof_47c42bc42b223290ff32506c
import Definitions.hex_9c.hex_81.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F012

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

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.
section StepProcesses

end StepProcesses

-- Convergence of convex combinations of the step processes, for generic weights.


variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {a : ℕ → StdSimplex ℝ ℕ} {M : Ω → ℝ}

variable [IsFiniteMeasure P]


theorem solution (hs : Submartingale S 𝓕 P)
    (ha0 : ∀ n, ∀ m < n, (a n).weights m = 0) {t : ι} {k n : ℕ}
    (hk : denseEnum ι k = t) (hkn : k < n) :
    ((a n).weights.sum fun m r ↦ r • predictableSeqStep P S 𝓕 m) t =ᵐ[P]
      S t - ((a n).weights.sum fun m r ↦ r • martingaleSeqStep P S 𝓕 m) t := by
  first
  | exact Prove2MeSourceProof.h_47c42bc42b223290ff32506c
  | apply Prove2MeSourceProof.h_47c42bc42b223290ff32506c <;> assumption
