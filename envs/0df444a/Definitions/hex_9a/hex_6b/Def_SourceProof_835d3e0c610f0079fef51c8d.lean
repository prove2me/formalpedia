-- Prove2me | Definitions.hex_9a.hex_6b.Def_SourceProof_835d3e0c610f0079fef51c8d
-- name    : SourceProof_835d3e0c610f0079fef51c8d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:22:18.278461+00:00
-- url     : https://prove2.me/theorems/9a6b2fbc-01a7-47f6-a8bb-05cc57f3c879
-- title:
--   Source proof: exists edist modification holder aux
-- statement:
--   This module preserves the source proof of exists edist modification holder aux in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L712-L724

import Definitions.hex_bc.hex_1d.Def_SourceProof_020fca39c683627872359c2d
import Definitions.hex_f3.hex_08.Def_SourceProof_a1cf280bb026b516406a2c2a
import Definitions.hex_a4.hex_75.Def_SourceProof_ce03a67f7e0aea1cdf20c74d
import Definitions.hex_f6.hex_1e.Def_SourceProof_ceef003ef78e7468e29c22f2_BM8fd8dc52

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

variable [IsFiniteMeasure P]

theorem _root_.Prove2MeSourceProof.h_835d3e0c610f0079fef51c8d (hT : HasCoveringExponent U c d)
    (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p) :
    ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ t ∈ U, ∀ᵐ ω ∂P, edist (Y t ω) (X t ω) = 0) ∧
      (∀ ω, ∃ C : ℝ≥0, HolderOnWith C β (Y · ω) U) ∧ IsLimitOfIndicator Y X P U := by
  classical
  refine ⟨ProbabilityTheory.holderModification X β p U, ?_, ?_, ?_, ?_⟩
  · exact _root_.Prove2MeSourceProof.h_ce03a67f7e0aea1cdf20c74d hT hU hX hc hd_pos hdq_lt hβ_pos hβ_lt
  · exact _root_.Prove2MeSourceProof.h_ceef003ef78e7468e29c22f2 hT hU hX hc hd_pos hdq_lt hβ_pos hβ_lt
  · exact _root_.Prove2MeSourceProof.h_a1cf280bb026b516406a2c2a hT hU hX hβ_pos
  · exact _root_.Prove2MeSourceProof.h_020fca39c683627872359c2d hT hU hX hc hd_pos hdq_lt hβ_pos hβ_lt
end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


