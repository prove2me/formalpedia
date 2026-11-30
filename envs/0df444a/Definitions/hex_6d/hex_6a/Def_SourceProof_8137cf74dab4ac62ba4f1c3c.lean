-- Prove2me | Definitions.hex_6d.hex_6a.Def_SourceProof_8137cf74dab4ac62ba4f1c3c
-- name    : SourceProof_8137cf74dab4ac62ba4f1c3c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:11:31.172936+00:00
-- url     : https://prove2.me/theorems/6d6aa9bf-c1d0-4827-b764-1c240b734e72
-- title:
--   Source proof: continuous On of mem holder Set
-- statement:
--   This module preserves the source proof of continuous On of mem holder Set in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L364-L368

import Definitions.hex_10.hex_4d.Def_BrownianMotion_Continuity_KolmogorovChentsov_F000_BM8fd8dc52
import Definitions.hex_1c.hex_26.Def_SourceProof_4f8511c3b95aaf1437ee0bb9

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/

@[expose] public section

open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

section HolderSet

theorem _root_.Prove2MeSourceProof.h_8137cf74dab4ac62ba4f1c3c (hT : HasCoveringExponent U c d)
    (hp_pos : 0 < p) (hβ_pos : 0 < β)
    {T' : Set T} {ω : Ω} (hω : ω ∈ holderSet X T' p β U) :
    ContinuousOn (fun (t : T') ↦ X t ω) {x : T' | ↑x ∈ U} :=
  (_root_.Prove2MeSourceProof.h_4f8511c3b95aaf1437ee0bb9 hT hp_pos hβ_pos hω).continuousOn hβ_pos
end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


