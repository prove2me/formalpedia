-- Prove2me | solution 1 for top_mem_denseSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:23:53.25813+00:00
-- url     : https://prove2.me/submissions/6d1afde9-de69-441f-8eb5-3cfcc4c94cbf

import Theorems.hex_d3.hex_0f.Thm_bot_mem_denseSet
import Definitions.hex_20.hex_a2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

theorem solution (ι : Type*) [Preorder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [SecondCountableTopology ι] : ⊤ ∈ denseSet ι := by simp [denseSet]
