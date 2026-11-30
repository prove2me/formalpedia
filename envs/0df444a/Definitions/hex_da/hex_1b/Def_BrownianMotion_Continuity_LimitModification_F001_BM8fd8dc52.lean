-- Prove2me | Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
-- name    : BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:26:04.495169+00:00
-- url     : https://prove2.me/theorems/da1bac5d-2114-430b-9626-ca8a2aa222b6
-- title:
--   BrownianMotion definitions: Limit Modification
-- statement:
--   This module preserves the definitions and supporting declarations in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L160-L169

import Definitions.hex_74.hex_0f.Def_BrownianMotion_Continuity_LimitModification_F000_BM8fd8dc52
import Definitions.hex_8c.hex_ba.Def_SourceProof_4996c5cbc260179acd81970e

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

section aux

end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → E} {c : ℝ≥0∞}
  {U : Set T}

section IndicatorProcess

variable {A : Set Ω} [hE : Nonempty E]

end IndicatorProcess

variable [PseudoEMetricSpace E] [hE : Nonempty E]
  [TopologicalSpace T] [SecondCountableTopology T]

open Classical in
/-- A class of processes built from an other. Used to ensure measurability. -/
def IsLimitOfIndicator (Y X : T → Ω → E) (P : Measure Ω) (U : Set T) : Prop :=
  ∃ (A : Set Ω), MeasurableSet A ∧
    (∀ᵐ ω ∂P, ω ∈ A) ∧
    (∀ t ∈ U, ∀ ω ∈ A, ∃ c, Tendsto (fun t' : denseCountable T ↦ X t' ω)
      (comap Subtype.val (𝓝 t)) (𝓝 c)) ∧
    (∀ t ∈ U, ∀ ω, edist (Y t ω) (_root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e.extend
      (fun t' : denseCountable T ↦ indicatorProcess X A t' ω) t) = 0) ∧
    ∀ t ∉ U, ∀ ω, edist (Y t ω) hE.some = 0
end ProbabilityTheory


