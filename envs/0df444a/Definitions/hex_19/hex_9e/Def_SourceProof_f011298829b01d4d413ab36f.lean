-- Prove2me | Definitions.hex_19.hex_9e.Def_SourceProof_f011298829b01d4d413ab36f
-- name    : SourceProof_f011298829b01d4d413ab36f
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:25:58.476664+00:00
-- url     : https://prove2.me/theorems/199e5369-0bf8-4b9e-9728-ce47604c4059
-- title:
--   Source proof: indicator Process apply
-- statement:
--   This module preserves the source proof of indicator Process apply in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L107-L111

import Definitions.hex_74.hex_0f.Def_BrownianMotion_Continuity_LimitModification_F000_BM8fd8dc52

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

@[simp]
theorem _root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f (X : T → Ω → E) (A : Set Ω) (t : T) (ω : Ω)
    [Decidable (ω ∈ A)] :
    indicatorProcess X A t ω = if ω ∈ A then X t ω else hE.some := by
  simp [indicatorProcess]
end IndicatorProcess

variable [PseudoEMetricSpace E] [hE : Nonempty E]
  [TopologicalSpace T] [SecondCountableTopology T]

end ProbabilityTheory


