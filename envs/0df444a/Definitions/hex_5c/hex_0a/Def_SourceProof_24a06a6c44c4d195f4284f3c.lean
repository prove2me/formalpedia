-- Prove2me | Definitions.hex_5c.hex_0a.Def_SourceProof_24a06a6c44c4d195f4284f3c
-- name    : SourceProof_24a06a6c44c4d195f4284f3c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:15:29.143475+00:00
-- url     : https://prove2.me/theorems/5c0aeb7c-f57f-4e62-a04f-20409a7f68b6
-- title:
--   Source proof: exists tendsto of mem holder Set
-- statement:
--   This module preserves the source proof of exists tendsto of mem holder Set in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L370-L377

import Definitions.hex_10.hex_4d.Def_BrownianMotion_Continuity_KolmogorovChentsov_F000_BM8fd8dc52
import Definitions.hex_d4.hex_80.Def_SourceProof_21d0d2b13ef0f8286ce422fe
import Definitions.hex_e5.hex_48.Def_SourceProof_62dfde857e76a0eeed3ee854_BM8fd8dc52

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

theorem _root_.Prove2MeSourceProof.h_24a06a6c44c4d195f4284f3c [CompleteSpace E]
    (hT : HasCoveringExponent U c d) (hU : IsOpen U)
    (hp_pos : 0 < p) (hβ_pos : 0 < β)
    {T' : Set T} (hT'_dense : Dense T') {ω : Ω} (hω : ω ∈ holderSet X T' p β U)
    (t : T) (htU : t ∈ U) :
    ∃ c, Tendsto (fun t' : T' ↦ X t' ω) (comap Subtype.val (𝓝 t)) (𝓝 c) :=
  (fun p2mMethodArg0 p2mMethodArg1 => _root_.Prove2MeSourceProof.h_62dfde857e76a0eeed3ee854 p2mMethodArg0 p2mMethodArg1 (_root_.Prove2MeSourceProof.h_21d0d2b13ef0f8286ce422fe hT hp_pos hβ_pos hω)) hT'_dense hU t
    htU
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


