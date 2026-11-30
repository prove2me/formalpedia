-- Prove2me | Definitions.hex_3e.hex_7b.Def_SourceProof_7960d5c38b8eae775e86c6b9
-- name    : SourceProof_7960d5c38b8eae775e86c6b9
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:14:41.978707+00:00
-- url     : https://prove2.me/theorems/3e7b9979-64e1-4aaa-9f69-a74894a6677f
-- title:
--   Source proof: measurable edist holder Modification
-- statement:
--   This module preserves the source proof of measurable edist holder Modification in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L591-L601

import Definitions.hex_35.hex_8e.Def_SourceProof_a889023bee5b584a2387513d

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

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

theorem _root_.Prove2MeSourceProof.h_7960d5c38b8eae775e86c6b9 {β₁ β₂ : ℝ≥0}
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < (q - d) / p)
    (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < (q - d) / p)
    (s t : T) :
    Measurable (fun ω ↦ edist (holderModification X β₁ p U s ω)
      (holderModification X β₂ p U t ω)) :=
  _root_.Prove2MeSourceProof.h_a889023bee5b584a2387513d hU hU hT hT hX hX hc hc hd_pos hd_pos hdq_lt hdq_lt
    hβ₁_pos hβ₂_pos hβ₁_lt hβ₂_lt hX.measurablePair s t
variable [IsFiniteMeasure P]

end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


