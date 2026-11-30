-- Prove2me | Definitions.hex_da.hex_1c.Def_SourceProof_b851c5e7a25b1bbd6255caf6
-- name    : SourceProof_b851c5e7a25b1bbd6255caf6
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:44:43.187059+00:00
-- url     : https://prove2.me/theorems/da1c203b-2e2c-4765-a4f4-8d7105b57527
-- title:
--   Source proof: measurable edist
-- statement:
--   This module preserves the source proof of measurable edist in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L327-L339

import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Definitions.hex_8f.hex_c5.Def_SourceProof_1bd86707b36fe8af2e0c458d_BM8fd8dc52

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

namespace IsLimitOfIndicator
theorem _root_.Prove2MeSourceProof.h_b851c5e7a25b1bbd6255caf6
    {T : Type*} [PseudoEMetricSpace T] [SecondCountableTopology T]
    [MeasurableSpace E] [BorelSpace E]
    {Y X Z X' : T → Ω → E} {U₁ U₂ : Set T}
    (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (hX_pair : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X i ω, X' j ω))
    (hY : IsLimitOfIndicator Y X P U₁) (hZ : IsLimitOfIndicator Z X' P U₂)
    (s t : T) :
    Measurable (fun ω ↦ edist (Y s ω) (Z t ω)) := by
  borelize (E × E)
  refine StronglyMeasurable.measurable ?_
  exact continuous_edist.stronglyMeasurable.comp_measurable
    ((fun p2mMethodArg0 p2mMethodArg1 p2mMethodArg2 => _root_.Prove2MeSourceProof.h_1bd86707b36fe8af2e0c458d p2mMethodArg0 p2mMethodArg1 p2mMethodArg2 hY) hX hX' hX_pair hZ s t)
end IsLimitOfIndicator

end ProbabilityTheory


