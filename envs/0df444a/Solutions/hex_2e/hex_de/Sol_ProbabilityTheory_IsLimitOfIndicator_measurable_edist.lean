-- Prove2me | solution 1 for ProbabilityTheory.IsLimitOfIndicator.measurable_edist
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:25:22.043354+00:00
-- url     : https://prove2.me/submissions/92b021a5-54dd-4371-9b69-1ea0fe03c73b

import Definitions.hex_da.hex_1c.Def_SourceProof_b851c5e7a25b1bbd6255caf6
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → E} {c : ℝ≥0∞}
  {U : Set T}

section IndicatorProcess

variable {A : Set Ω} [hE : Nonempty E]

end IndicatorProcess

variable [PseudoEMetricSpace E] [hE : Nonempty E]
  [TopologicalSpace T] [SecondCountableTopology T]

theorem solution
    {T : Type*} [PseudoEMetricSpace T] [SecondCountableTopology T]
    [MeasurableSpace E] [BorelSpace E]
    {Y X Z X' : T → Ω → E} {U₁ U₂ : Set T}
    (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (hX_pair : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X i ω, X' j ω))
    (hY : IsLimitOfIndicator Y X P U₁) (hZ : IsLimitOfIndicator Z X' P U₂)
    (s t : T) :
    Measurable (fun ω ↦ edist (Y s ω) (Z t ω)) := by
  exact Prove2MeSourceProof.h_b851c5e7a25b1bbd6255caf6 hX hX' hX_pair hY hZ s t
