-- Prove2me | Definitions.hex_5c.hex_08.Def_SourceProof_3a0236751b4629204574edab
-- name    : SourceProof_3a0236751b4629204574edab
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:09:16.297036+00:00
-- url     : https://prove2.me/theorems/5c08c74d-b63d-558f-b829-d2a51f9f7506
-- title:
--   Source proof: komlos convex weights
-- statement:
--   This module preserves the source proof of komlos convex weights in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L345-L355

import Batteries.Tactic.OpenPrivate
import Definitions.hex_5b.hex_c8.Def_BrownianMotion_StochasticIntegral_Komlos_F002
import Definitions.hex_a5.hex_81.Def_SourceProof_53c0ad052b7a7bd62948a507

open private komlosStage komlosStage_congr komlosStage_lim from Definitions.hex_5b.hex_c8.Def_BrownianMotion_StochasticIntegral_Komlos_F002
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

end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

theorem _root_.Prove2MeSourceProof.h_3a0236751b4629204574edab {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M) :
    ∃ (cw : ℕ → ℕ → StdSimplex ℝ ℕ),
    (∀ k : ℕ, ∃ glim : E, Tendsto (komlosFormula x cw k k) atTop (𝓝 glim))
    ∧ (∀ k n, ∀ m < n, (cw k n).weights m = 0) := by
  let cw (k : ℕ) : ℕ → StdSimplex ℝ ℕ := (komlosStage hx k).val k
  have transfer (k : ℕ) : komlosFormula x cw k = komlosFormula x (komlosStage hx k) k :=
    _root_.Prove2MeSourceProof.h_53c0ad052b7a7bd62948a507 x (fun i hi ↦ komlosStage_congr hx i k hi)
  use cw
  constructor
  · intro k; simp [transfer k, komlosStage_lim hx k]
  · intro k; exact (komlosStage hx k).prop k (le_refl k)
-- todo: check measurability hypothesis/conclusion


