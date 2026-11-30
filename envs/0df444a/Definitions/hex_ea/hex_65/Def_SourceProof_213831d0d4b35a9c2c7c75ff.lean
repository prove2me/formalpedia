-- Prove2me | Definitions.hex_ea.hex_65.Def_SourceProof_213831d0d4b35a9c2c7c75ff
-- name    : SourceProof_213831d0d4b35a9c2c7c75ff
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:45:52.78648+00:00
-- url     : https://prove2.me/theorems/ea65614c-8205-452f-bb94-3e4771e9778f
-- title:
--   Source proof: convex Tail self
-- statement:
--   This module preserves the source proof of convex Tail self in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L157-L158

import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/

@[expose] public section

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

theorem _root_.Prove2MeSourceProof.h_213831d0d4b35a9c2c7c75ff (x : ℕ → E) : x ∈ convexTail x :=
  fun n ↦ subset_convexHull ℝ _ ⟨0, by simp⟩
end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

-- todo: check measurability hypothesis/conclusion


