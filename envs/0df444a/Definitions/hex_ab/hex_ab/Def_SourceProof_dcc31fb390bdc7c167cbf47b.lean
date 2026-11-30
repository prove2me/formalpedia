-- Prove2me | Definitions.hex_ab.hex_ab.Def_SourceProof_dcc31fb390bdc7c167cbf47b
-- name    : SourceProof_dcc31fb390bdc7c167cbf47b
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:24:46.853987+00:00
-- url     : https://prove2.me/theorems/ababa36f-b2a0-42a8-af77-271cdeaa1452
-- title:
--   Source proof: weights sum mem convex Tail
-- statement:
--   This module preserves the source proof of weights sum mem convex Tail in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L160-L170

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


theorem _root_.Prove2MeSourceProof.h_dcc31fb390bdc7c167cbf47b {x y : ℕ → E} (hy : y ∈ convexTail x) {w : ℕ → StdSimplex ℝ ℕ}
    (hw : ∀ n, ∀ m < n, (w n).weights m = 0) :
    (fun n ↦ (w n).weights.sum fun m r ↦ r • y m) ∈ convexTail x := by
  intro n
  refine Convex.sum_mem (convex_convexHull ℝ _) (fun m _ ↦ (w n).nonneg m) (w n).total
    fun m hm ↦ convexHull_mono ?_ (hy m)
  have hnm : n ≤ m := not_lt.1 fun h ↦ Finsupp.mem_support_iff.1 hm (hw n m h)
  rintro _ ⟨j, rfl⟩
  exact ⟨m - n + j, congrArg x (by omega)⟩
end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

-- todo: check measurability hypothesis/conclusion


