-- Prove2me | Definitions.hex_00.hex_66.Def_SourceProof_983c2ef736e42274b1b3ac6e
-- name    : SourceProof_983c2ef736e42274b1b3ac6e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:20.77265+00:00
-- url     : https://prove2.me/theorems/0066f46f-2e12-44d5-a4f2-36dd84118a0f
-- title:
--   Source proof: indistinguishable of edist modification on
-- statement:
--   This module preserves the source proof of indistinguishable of edist modification on in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L776-L793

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

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

open TopologicalSpace in
theorem _root_.Prove2MeSourceProof.h_983c2ef736e42274b1b3ac6e {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoEMetricSpace E] [TopologicalSpace T]
    [SeparableSpace T] {P : Measure Ω} {U : Set T} (hU : IsOpen U)
    {X Y : T → Ω → E}
    (hX : ∀ᵐ ω ∂P, ContinuousOn (X · ω) U) (hY : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) U)
    (h : ∀ t ∈ U, ∀ᵐ ω ∂P, edist (X t ω) (Y t ω) = 0) :
    ∀ᵐ ω ∂P, ∀ t ∈ U, edist (X t ω) (Y t ω) = 0 := by
  let ⟨D, D_countable, D_dense⟩ := ‹SeparableSpace T›
  have DU_countable : (D ∩ U).Countable := D_countable.mono Set.inter_subset_left
  have eq (ht : ∀ t ∈ (D ∩ U), ∀ᵐ ω ∂P, edist (X t ω) (Y t ω) = 0) :
      ∀ᵐ ω ∂P, ∀ t ∈ (D ∩ U), edist (X t ω) (Y t ω) = 0 := (ae_ball_iff DU_countable).mpr ht
  filter_upwards [hX, hY, eq (fun t ht ↦ h t ht.2)] with ω hX hY h t htU
  suffices Set.EqOn (fun t ↦ edist (X t ω) (Y t ω)) 0 U from this htU
  refine Set.EqOn.of_subset_closure h ?_ (by fun_prop) Set.inter_subset_right ?_
  · intro s hsU
    exact (hX s hsU).edist (hY s hsU)
  exact _root_.Prove2MeSourceProof.h_5fb20f6a7c70eebcec06cf3e D_dense hU
end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


