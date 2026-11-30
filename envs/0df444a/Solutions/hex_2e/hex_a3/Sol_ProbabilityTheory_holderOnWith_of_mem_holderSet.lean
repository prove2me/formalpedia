-- Prove2me | solution 1 for ProbabilityTheory.holderOnWith_of_mem_holderSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:38:04.28142+00:00
-- url     : https://prove2.me/submissions/b7a6286d-cbea-404e-8f67-f997fa814f8a

import Definitions.hex_1c.hex_26.Def_SourceProof_4f8511c3b95aaf1437ee0bb9
import Definitions.hex_10.hex_4d.Def_BrownianMotion_Continuity_KolmogorovChentsov_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

theorem solution (hT : HasCoveringExponent U c d)
    (hp_pos : 0 < p) (hβ_pos : 0 < β)
    {T' : Set T} {ω : Ω} (hω : ω ∈ holderSet X T' p β U) :
    letI C ω := ⨆ (s : (T' ∩ U : Set T)) (t : (T' ∩ U : Set T)),
      edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)
    HolderOnWith (C ω ^ p⁻¹).toNNReal β (fun (t : T') ↦ X t ω) {t' | (t' : T) ∈ U} := by
  first
  | exact Prove2MeSourceProof.h_4f8511c3b95aaf1437ee0bb9
  | apply Prove2MeSourceProof.h_4f8511c3b95aaf1437ee0bb9 <;> assumption
