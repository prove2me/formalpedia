-- Prove2me | Definitions.hex_d4.hex_80.Def_SourceProof_21d0d2b13ef0f8286ce422fe
-- name    : SourceProof_21d0d2b13ef0f8286ce422fe
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:11:17.001394+00:00
-- url     : https://prove2.me/theorems/d480a701-3f11-4169-b832-e1a4611a983f
-- title:
--   Source proof: uniform Continuous On of mem holder Set
-- statement:
--   This module preserves the source proof of uniform Continuous On of mem holder Set in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L357-L362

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

theorem _root_.Prove2MeSourceProof.h_21d0d2b13ef0f8286ce422fe
    (hT : HasCoveringExponent U c d)
    (hp_pos : 0 < p) (hβ_pos : 0 < β)
    {T' : Set T} {ω : Ω} (hω : ω ∈ holderSet X T' p β U) :
    UniformContinuousOn (fun (t : T') ↦ X t ω) {x : T' | ↑x ∈ U} :=
      (_root_.Prove2MeSourceProof.h_4f8511c3b95aaf1437ee0bb9 hT hp_pos hβ_pos hω).uniformContinuousOn hβ_pos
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


