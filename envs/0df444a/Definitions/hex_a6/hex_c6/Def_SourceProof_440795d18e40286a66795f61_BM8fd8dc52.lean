-- Prove2me | Definitions.hex_a6.hex_c6.Def_SourceProof_440795d18e40286a66795f61_BM8fd8dc52
-- name    : SourceProof_440795d18e40286a66795f61_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:07.175202+00:00
-- url     : https://prove2.me/theorems/a6c696fe-69b6-5101-868f-e2c2d03fb4a4
-- title:
--   Source proof: measurable Set edist eq On zero of continuous
-- statement:
--   This module preserves the source proof of measurable Set edist eq On zero of continuous in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L271-L298

import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Definitions.hex_0e.hex_1b.Def_SourceProof_5fb20f6a7c70eebcec06cf3e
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

theorem _root_.Prove2MeSourceProof.h_440795d18e40286a66795f61 [SecondCountableTopology T]
    {f g : T → Ω → E} (hU : IsOpen U)
    (hf : ∀ ω, ContinuousOn (f · ω) U) (hg : ∀ ω, ContinuousOn (g · ω) U)
    (h_meas : ∀ t, Measurable (fun ω ↦ edist (f t ω) (g t ω))) :
    MeasurableSet {ω | ∀ t ∈ U, edist (f t ω) (g t ω) = 0} := by
  obtain ⟨T', hT'_countable, hT'_dense⟩ := TopologicalSpace.exists_countable_dense T
  have : {ω | ∀ t ∈ U, edist (f t ω) (g t ω) = 0}
      = {ω | ∀ (t : T'), ↑t ∈ U → edist (f t ω) (g t ω) = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Subtype.forall]
    refine ⟨fun h t _ ↦ h t, fun h ↦ ?_⟩
    have h_eqOn : Set.EqOn (fun t ↦ edist (f t ω) (g t ω)) 0 (T' ∩ U) := by
      intro t htU
      exact h t htU.1 htU.2
    refine Set.EqOn.of_subset_closure h_eqOn ?_ (by fun_prop) Set.inter_subset_right ?_
    · intro x hx
      exact (hf ω x hx).edist (hg ω x hx)
    · exact _root_.Prove2MeSourceProof.h_5fb20f6a7c70eebcec06cf3e hT'_dense hU
  rw [this]
  have : {ω | ∀ (t : T'), ↑t ∈ U → edist (f t ω) (g t ω) = 0}
      = ⋂ (t : T') (ht : ↑t ∈ U), {ω | edist (f t ω) (g t ω) = 0} := by ext; simp
  rw [this]
  have : Countable T' := hT'_countable
  refine MeasurableSet.iInter (fun t ↦ ?_)
  by_cases htU : ↑t ∈ U
  · simp only [htU, Set.iInter_true]
    exact StronglyMeasurable.measurableSet_eq_fun (h_meas t).stronglyMeasurable (by fun_prop)
  · simp [htU]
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


