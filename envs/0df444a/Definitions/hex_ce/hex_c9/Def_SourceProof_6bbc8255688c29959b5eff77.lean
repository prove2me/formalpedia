-- Prove2me | Definitions.hex_ce.hex_c9.Def_SourceProof_6bbc8255688c29959b5eff77
-- name    : SourceProof_6bbc8255688c29959b5eff77
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:12.392851+00:00
-- url     : https://prove2.me/theorems/cec985d4-b3c3-5ac8-9991-cbdda8811372
-- title:
--   Source proof: measure add ge le add measure ge half
-- statement:
--   This module preserves the source proof of measure add ge le add measure ge half in the Kolmogorov Chentsov Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L59-L68

import Definitions.hex_7a.hex_5e.Def_SourceProof_eaa1ae973c34e3b4caf7eab3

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

theorem _root_.Prove2MeSourceProof.h_6bbc8255688c29959b5eff77 {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ≥0∞} {x : ℝ≥0∞} :
    P {ω | x ≤ f ω + g ω} ≤ P {ω | x / 2 ≤ f ω} + P {ω | x / 2 ≤ g ω} := by
  by_cases hx : x = ∞
  · simp only [hx, top_le_iff, ENNReal.add_eq_top]
    rw [ENNReal.top_div_of_ne_top (by finiteness)]
    simp only [top_le_iff]
    exact measure_union_le {ω | f ω = ∞} {ω | g ω = ∞}
  convert _root_.Prove2MeSourceProof.h_eaa1ae973c34e3b4caf7eab3 ENNReal.half_le_self using 2
  rw [ENNReal.sub_half hx]
end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

end PseudoEMetricSpace

end ProbabilityTheory


