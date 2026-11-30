-- Prove2me | Definitions.hex_c5.hex_ed.Def_SourceProof_fdebe5d5d49f6961eb7350d0
-- name    : SourceProof_fdebe5d5d49f6961eb7350d0
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:32.389988+00:00
-- url     : https://prove2.me/theorems/c5ed9330-1aa3-475a-b15c-2115fdd15947
-- title:
--   Source proof: komlos base
-- statement:
--   This module preserves the source proof of komlos base in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L249-L263

import Definitions.hex_9c.hex_c0.Def_BrownianMotion_StochasticIntegral_Komlos_F001
import Definitions.hex_e6.hex_12.Def_SourceProof_70b3fac99d8aa20b1e0f8bb6
import Definitions.hex_53.hex_5c.Def_SourceProof_903eaf40ceb02a50e8a6528a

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

theorem _root_.Prove2MeSourceProof.h_fdebe5d5d49f6961eb7350d0 {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M) :
    ∃ (cw : ℕ → ℕ → StdSimplex ℝ ℕ), (∃ glim : E,
    Tendsto (komlosFormula x cw 0 0) atTop (𝓝 glim)) ∧ ∀ n, ∀ m < n, (cw 0 n).weights m = 0 := by
  obtain ⟨g, h_convex, lim, hlim⟩ := _root_.Prove2MeSourceProof.h_70b3fac99d8aa20b1e0f8bb6 (hx 0)
  let cw (n : ℕ) := Classical.choose (_root_.Prove2MeSourceProof.h_903eaf40ceb02a50e8a6528a h_convex n)
  use (fun k ↦ cw)
  have hg (n : ℕ) : g n = (cw n).weights.sum (fun m cwm ↦ cwm • x 0 m) := by
    exact (Classical.choose_spec (_root_.Prove2MeSourceProof.h_903eaf40ceb02a50e8a6528a h_convex n)).1
  unfold komlosFormula
  constructor
  · use lim
    apply Tendsto.congr hg
    exact hlim
  · intro n
    exact (Classical.choose_spec (_root_.Prove2MeSourceProof.h_903eaf40ceb02a50e8a6528a h_convex n)).2
open StdSimplex

-- todo: check measurability hypothesis/conclusion


