-- Prove2me | Definitions.hex_a4.hex_d7.Def_SourceProof_f84bcff81c971d2453944477
-- name    : SourceProof_f84bcff81c971d2453944477
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:11:01.376079+00:00
-- url     : https://prove2.me/theorems/a4d7c4ef-a1b7-4920-ab61-46d3e60e443d
-- title:
--   Source proof: of edist eq zero
-- statement:
--   This module preserves the source proof of of edist eq zero in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L52-L58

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

theorem _root_.Prove2MeSourceProof.h_f84bcff81c971d2453944477 {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hX : Measurable X)
    (h_eq_zero : ∀ ω, edist (Y ω) (X ω) = 0) :
    Measurable Y :=
  fun _ hs ↦ (hX hs).congr <| Set.ext fun ω ↦
    ((EMetric.inseparable_iff.mpr (h_eq_zero ω)).mem_measurableSet_iff hs).symm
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


