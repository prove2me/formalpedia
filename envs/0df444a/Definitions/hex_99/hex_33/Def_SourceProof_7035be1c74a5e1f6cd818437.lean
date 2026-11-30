-- Prove2me | Definitions.hex_99.hex_33.Def_SourceProof_7035be1c74a5e1f6cd818437
-- name    : SourceProof_7035be1c74a5e1f6cd818437
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:20.247346+00:00
-- url     : https://prove2.me/theorems/99337604-4369-4210-b934-23d9c65c6da2
-- title:
--   Source proof: komlos uniform convergence
-- statement:
--   This module preserves the source proof of komlos uniform convergence in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L390-L402

import Definitions.hex_3e.hex_eb.Def_SourceProof_4669e2699f1985b811583f9a
import Definitions.hex_89.hex_77.Def_SourceProof_c16f195a539d7f403c9d10cf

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

omit [CompleteSpace E] in

theorem _root_.Prove2MeSourceProof.h_7035be1c74a5e1f6cd818437 (x : ℕ → ℕ → E) {cw : ℕ → ℕ → StdSimplex ℝ ℕ}
    (hcw : ∀ k n, ∀ m < n, (cw k n).weights m = 0) {i : ℕ} {lim : E}
    (hlim : Tendsto (komlosFormula x cw i i) atTop (𝓝 lim)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ i, dist (komlosFormula x cw k i n) lim < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.1 (_root_.Prove2MeSourceProof.h_c16f195a539d7f403c9d10cf hlim) ε hε)
  refine ⟨N, fun n hn k hk ↦ ?_⟩
  rw [dist_comm]
  exact hN n hn ⟨_, _root_.Prove2MeSourceProof.h_4669e2699f1985b811583f9a x hcw hk⟩
-- todo: check measurability hypothesis/conclusion


