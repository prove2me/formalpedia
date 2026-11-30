-- Prove2me | Definitions.hex_aa.hex_8a.Def_SourceProof_f475164225cfc72624a6d49f
-- name    : SourceProof_f475164225cfc72624a6d49f
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:13:16.771052+00:00
-- url     : https://prove2.me/theorems/aa8ab044-f7fa-51fc-ab59-5c22820c05b1
-- title:
--   Source proof: komlos convex weights diagonal
-- statement:
--   This module preserves the source proof of komlos convex weights diagonal in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L404-L412

import Definitions.hex_5c.hex_08.Def_SourceProof_3a0236751b4629204574edab
import Definitions.hex_99.hex_33.Def_SourceProof_7035be1c74a5e1f6cd818437
import Definitions.hex_da.hex_fb.Def_SourceProof_d4383b93b5184835b3bdcdf9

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

theorem _root_.Prove2MeSourceProof.h_f475164225cfc72624a6d49f {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M) :
    ∃ (η : ℕ → StdSimplex ℝ ℕ), (∀ n, ∀ m < n, (η n).weights m = 0) ∧ ∀ i : ℕ,
    ∃ glim : E, Tendsto (fun n ↦ (η n).weights.sum (fun m ηm ↦ ηm • x i m)) atTop (𝓝 glim) := by
  obtain ⟨cw, hlim, hcw⟩ := _root_.Prove2MeSourceProof.h_3a0236751b4629204574edab hx
  refine ⟨fun n ↦ Convexity.iteratedComb cw n n, fun n ↦ _root_.Prove2MeSourceProof.h_d4383b93b5184835b3bdcdf9 hcw n n, fun i ↦ ?_⟩
  obtain ⟨lim, hlim⟩ := hlim i
  refine ⟨lim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := _root_.Prove2MeSourceProof.h_7035be1c74a5e1f6cd818437 x hcw hlim ε hε
  exact ⟨max N i, fun n hn ↦ hN n (le_of_max_le_left hn) n (le_of_max_le_right hn)⟩
-- todo: check measurability hypothesis/conclusion


