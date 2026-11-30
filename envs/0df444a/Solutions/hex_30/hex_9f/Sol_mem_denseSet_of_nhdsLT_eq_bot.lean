-- Prove2me | solution 1 for mem_denseSet_of_nhdsLT_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:31:22.623226+00:00
-- url     : https://prove2.me/submissions/215ff039-360f-4bb4-a797-7ac607291d67

import Theorems.hex_d0.hex_aa.Thm_mem_denseSet_of_nhdsGT_eq_bot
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


theorem solution {ι : Type*} [Preorder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [SecondCountableTopology ι] {t : ι} (ht : 𝓝[<] t = ⊥) :
    t ∈ denseSet ι := .inr ht
