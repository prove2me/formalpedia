-- Prove2me | solution 1 for tauMeshLift_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:48:20.286997+00:00
-- url     : https://prove2.me/submissions/9708f28b-d0b5-441e-9b02-bc22f08f8b20

import Definitions.hex_7d.hex_d3.Def_SourceProof_83cdda44aae7f0798a4594d6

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

@[simp]
theorem solution {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) (c : ℝ) (ω : Ω) :
    tauMeshLift S 𝓕 P n c ω ≠ ⊤ := by
  first
  | exact Prove2MeSourceProof.h_83cdda44aae7f0798a4594d6
  | apply Prove2MeSourceProof.h_83cdda44aae7f0798a4594d6 <;> assumption

