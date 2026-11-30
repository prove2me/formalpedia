-- Prove2me | Definitions.hex_7a.hex_5e.Def_SourceProof_eaa1ae973c34e3b4caf7eab3
-- name    : SourceProof_eaa1ae973c34e3b4caf7eab3
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:59:17.205403+00:00
-- url     : https://prove2.me/theorems/7a5ec3de-9c51-4f11-8485-166ced9f10a5
-- title:
--   Source proof: measure add ge le add measure ge
-- statement:
--   This module preserves the source proof of measure add ge le add measure ge in the Kolmogorov Chentsov Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L43-L57

import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Mathlib.Data.Set.FiniteExhaustion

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

theorem _root_.Prove2MeSourceProof.h_eaa1ae973c34e3b4caf7eab3 {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ≥0∞} {x u : ℝ≥0∞} (hu : u ≤ x) :
    P {ω | x ≤ f ω + g ω} ≤ P {ω | u ≤ f ω} + P {ω | x - u ≤ g ω} := by
  calc P {ω | x ≤ f ω + g ω}
  _ = P {ω | u + (x - u) ≤ f ω + g ω} := by
    congr with ω
    congr!
    exact (add_tsub_cancel_of_le hu).symm
  _ ≤ P ({ω | u ≤ f ω} ∪ {ω | (x - u) ≤ g ω}) := by
    refine measure_mono fun ω ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    contrapose!
    rintro ⟨h₁, h₂⟩
    gcongr
  _ ≤ P {ω | u ≤ f ω} + P {ω | x - u ≤ g ω} := measure_union_le _ _
end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

end PseudoEMetricSpace

end ProbabilityTheory


