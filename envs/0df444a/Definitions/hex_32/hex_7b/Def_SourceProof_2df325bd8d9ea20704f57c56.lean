-- Prove2me | Definitions.hex_32.hex_7b.Def_SourceProof_2df325bd8d9ea20704f57c56
-- name    : SourceProof_2df325bd8d9ea20704f57c56
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:11:29.487206+00:00
-- url     : https://prove2.me/theorems/327b3ecc-6897-4ae3-bc9e-4002d5460ba2
-- title:
--   Source proof: edist lim Under const
-- statement:
--   This module preserves the source proof of edist lim Under const in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L60-L66

import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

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

theorem _root_.Prove2MeSourceProof.h_2df325bd8d9ea20704f57c56 {T E : Type*} [PseudoEMetricSpace E] [Nonempty E]
    {c : E} {l : Filter T} [l.NeBot] :
    edist (limUnder l fun _ ↦ c) c = 0 := by
  rw [← EMetric.inseparable_iff]
  refine tendsto_nhds_unique_inseparable (f := fun t ↦ c) (l := l) ?_ ?_
  · exact tendsto_nhds_limUnder (⟨c, tendsto_const_nhds⟩ : ∃ c, Tendsto _ _ _)
  · exact tendsto_const_nhds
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

end ProbabilityTheory


