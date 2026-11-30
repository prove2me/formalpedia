-- Prove2me | Definitions.hex_35.hex_8e.Def_SourceProof_a889023bee5b584a2387513d
-- name    : SourceProof_a889023bee5b584a2387513d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:09:39.843612+00:00
-- url     : https://prove2.me/theorems/358efe48-1e76-4b6a-a404-78bb9e8aef1d
-- title:
--   Source proof: measurable edist holder Modification
-- statement:
--   This module preserves the source proof of measurable edist holder Modification in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L569-L589

import Definitions.hex_bc.hex_1d.Def_SourceProof_020fca39c683627872359c2d
import Definitions.hex_da.hex_1c.Def_SourceProof_b851c5e7a25b1bbd6255caf6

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

theorem _root_.Prove2MeSourceProof.h_a889023bee5b584a2387513d
    {U₁ U₂ : Set T} [DecidablePred (· ∈ U₁)] [DecidablePred (· ∈ U₂)]
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {X₁ X₂ : T → Ω → E} {c₁ c₂ : ℝ≥0∞} {p₁ p₂ q₁ q₂ d₁ d₂ : ℝ} {M₁ M₂ β₁ β₂ : ℝ≥0}
    (hT₁ : HasCoveringExponent U₁ c₁ d₁)
    (hT₂ : HasCoveringExponent U₂ c₂ d₂)
    (hX₁ : IsKolmogorovProcess X₁ P p₁ q₁ M₁)
    (hX₂ : IsKolmogorovProcess X₂ P p₂ q₂ M₂)
    (hc₁ : c₁ ≠ ∞) (hc₂ : c₂ ≠ ∞)
    (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hdq₁_lt : d₁ < q₁) (hdq₂_lt : d₂ < q₂)
    (hβ₁_pos : 0 < β₁) (hβ₂_pos : 0 < β₂)
    (hβ₁_lt : β₁ < (q₁ - d₁) / p₁) (hβ₂_lt : β₂ < (q₂ - d₂) / p₂)
    (hX₁₂ : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X₁ i ω, X₂ j ω))
    (s t : T) :
    Measurable (fun ω ↦ edist (holderModification X₁ β₁ p₁ U₁ s ω)
        (holderModification X₂ β₂ p₂ U₂ t ω)) :=
  _root_.Prove2MeSourceProof.h_b851c5e7a25b1bbd6255caf6
    hX₁.measurable hX₂.measurable hX₁₂
    (_root_.Prove2MeSourceProof.h_020fca39c683627872359c2d hT₁ hU₁ hX₁ hc₁ hd₁_pos hdq₁_lt hβ₁_pos hβ₁_lt)
    (_root_.Prove2MeSourceProof.h_020fca39c683627872359c2d hT₂ hU₂ hX₂ hc₂ hd₂_pos hdq₂_lt hβ₂_pos hβ₂_lt) s t
variable [IsFiniteMeasure P]

end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


