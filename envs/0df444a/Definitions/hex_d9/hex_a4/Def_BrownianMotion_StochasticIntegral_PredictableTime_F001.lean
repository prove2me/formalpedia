-- Prove2me | Definitions.hex_d9.hex_a4.Def_BrownianMotion_StochasticIntegral_PredictableTime_F001
-- name    : BrownianMotion_StochasticIntegral_PredictableTime_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:28:27.691903+00:00
-- url     : https://prove2.me/theorems/d9a41974-9040-467e-ab12-bf063de95497
-- title:
--   BrownianMotion definitions: Predictable Time
-- statement:
--   This module preserves the definitions and supporting declarations in the Predictable Time development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/PredictableTime.lean#L60-L71

import Definitions.hex_0f.hex_5a.Def_BrownianMotion_StochasticIntegral_PredictableTime_F000

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

@[expose] public section

open ProbabilityTheory ENNReal Filter
open scoped Topology

namespace MeasureTheory

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}

section Preorder

variable [Preorder ι] {𝓕 : Filtration ι mΩ}

variable [OrderBot ι]

/-- An accessible time is a stopping time whose graph is contained in the union of the graphs
a sequence of predictable times. -/
structure IsAccessibleTime (𝓕 : Filtration ι mΩ) (τ : Ω → WithTop ι) : Prop where
  isStoppingTime : IsStoppingTime 𝓕 τ
  stochIco_subset : ∃ σ : ℕ → Ω → WithTop ι,
    (∀ n, IsPredictableTime 𝓕 (σ n)) ∧ stochGraph τ ⊆ ⋃ n, stochGraph (σ n)
/-- An inaccessible time is a stopping time `τ` such that for any predictable time `σ`,
`P(σ = τ < ⊤) = 0`. -/
structure IsInacessibleTime (𝓕 : Filtration ι mΩ) (τ : Ω → WithTop ι) (P : Measure Ω) : Prop where
  isStoppingTime : IsStoppingTime 𝓕 τ
  measure_eq_lt_top_eq_zero : ∀ σ, IsPredictableTime 𝓕 σ → P {ω | τ ω = σ ω ∧ σ ω < ⊤} = 0
end Preorder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

variable {mΩ} {P : Measure Ω}

end MeasureTheory


