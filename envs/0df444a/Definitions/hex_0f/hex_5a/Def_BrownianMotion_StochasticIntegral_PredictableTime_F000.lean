-- Prove2me | Definitions.hex_0f.hex_5a.Def_BrownianMotion_StochasticIntegral_PredictableTime_F000
-- name    : BrownianMotion_StochasticIntegral_PredictableTime_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:16:32.53311+00:00
-- url     : https://prove2.me/theorems/0f5ac2e9-695e-4dc4-8da6-476f0c84f592
-- title:
--   BrownianMotion definitions: Predictable Time
-- statement:
--   This module preserves the definitions and supporting declarations in the Predictable Time development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/PredictableTime.lean#L34-L41

import Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000
import Definitions.hex_5b.hex_7a.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F001
import Definitions.hex_b3.hex_73.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F002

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

/-- The measurable space of the _strict past_ before `τ`. -/
@[instance_reducible]
def leftMeasurableSpace (𝓕 : Filtration ι mΩ) (τ : Ω → WithTop ι) : MeasurableSpace Ω :=
  𝓕 ⊥ ⊔ (MeasurableSpace.generateFrom {s | ∃ A t, MeasurableSet[𝓕 t] A ∧ s = A ∩ {ω | t < τ ω}})
/-- A predictable time is a random time whose graph is a predictable set. -/
def IsPredictableTime (𝓕 : Filtration ι mΩ) (τ : Ω → WithTop ι) : Prop :=
  MeasurableSet[𝓕.predictable] (stochIco τ (fun _ ↦ ⊤))
end Preorder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

variable {mΩ} {P : Measure Ω}

end MeasureTheory


