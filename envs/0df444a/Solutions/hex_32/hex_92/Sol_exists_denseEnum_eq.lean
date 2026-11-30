-- Prove2me | solution 1 for exists_denseEnum_eq
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:38:35.073776+00:00
-- url     : https://prove2.me/submissions/b823a224-2ec3-4a15-80d1-c985c78ac15e

import Definitions.hex_c2.hex_e3.Def_SourceProof_cf859487ad336c55e3dfe40a

import Definitions.hex_7f.hex_a3.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F002

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

theorem solution (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {d : ι}
    (hd : d ∈ denseSet ι) :
    ∃ k, denseEnum ι k = d := by
  first
  | exact Prove2MeSourceProof.h_cf859487ad336c55e3dfe40a
  | apply Prove2MeSourceProof.h_cf859487ad336c55e3dfe40a <;> assumption

