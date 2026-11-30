-- Prove2me | Definitions.hex_b5.hex_ce.Def_SourceProof_d3cfead58436f4959dbad7ff
-- name    : SourceProof_d3cfead58436f4959dbad7ff
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:15:07.699726+00:00
-- url     : https://prove2.me/theorems/b5cec7a6-1b61-5a11-857f-b0cf946df6b9
-- title:
--   Source proof: uniform Continuous On holder Modification
-- statement:
--   This module preserves the source proof of uniform Continuous On holder Modification in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L521-L528

import Definitions.hex_f3.hex_08.Def_SourceProof_a1cf280bb026b516406a2c2a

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

omit [MeasurableSpace E] [BorelSpace E] in
theorem _root_.Prove2MeSourceProof.h_d3cfead58436f4959dbad7ff
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M) (hβ_pos : 0 < β)
    (ω : Ω) :
    UniformContinuousOn (fun t : T ↦ holderModification X β p U t ω) U := by
  obtain ⟨C, hHolder⟩ := _root_.Prove2MeSourceProof.h_a1cf280bb026b516406a2c2a hT hU hX hβ_pos ω
  exact hHolder.uniformContinuousOn hβ_pos
variable [IsFiniteMeasure P]

end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


