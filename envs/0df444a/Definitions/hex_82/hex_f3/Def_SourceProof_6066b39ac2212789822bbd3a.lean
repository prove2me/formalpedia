-- Prove2me | Definitions.hex_82.hex_f3.Def_SourceProof_6066b39ac2212789822bbd3a
-- name    : SourceProof_6066b39ac2212789822bbd3a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:12.607139+00:00
-- url     : https://prove2.me/theorems/82f38694-33aa-5211-927b-f56e872b09ef
-- title:
--   Source proof: measurable Set edist eq zero of continuous
-- statement:
--   This module preserves the source proof of measurable Set edist eq zero of continuous in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L251-L269

import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.HolderNorm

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

theorem _root_.Prove2MeSourceProof.h_6066b39ac2212789822bbd3a [SecondCountableTopology T]
    {f g : T → Ω → E} (hf : ∀ ω, Continuous (f · ω)) (hg : ∀ ω, Continuous (g · ω))
    (h_meas : ∀ t, Measurable (fun ω ↦ edist (f t ω) (g t ω))) :
    MeasurableSet {ω | ∀ t, edist (f t ω) (g t ω) = 0} := by
  obtain ⟨T', hT'_countable, hT'_dense⟩ := TopologicalSpace.exists_countable_dense T
  have : {ω | ∀ (t : T), edist (f t ω) (g t ω) = 0}
      = {ω | ∀ (t : T'), edist (f t ω) (g t ω) = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Subtype.forall]
    refine ⟨fun h t _ ↦ h t, fun h ↦ ?_⟩
    rw [← funext_iff]
    exact Continuous.ext_on hT'_dense ((hf ω).edist (hg ω)) (by fun_prop) h
  rw [this]
  have : {ω | ∀ (t : T'), edist (f t ω) (g t ω) = 0}
      = ⋂ (t : T'), {ω | edist (f t ω ) (g t ω) = 0} := by ext; simp
  rw [this]
  have : Countable T' := hT'_countable
  refine MeasurableSet.iInter (fun t ↦ ?_)
  exact StronglyMeasurable.measurableSet_eq_fun (h_meas t).stronglyMeasurable (by fun_prop)
section HolderSet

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


