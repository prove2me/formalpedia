-- Prove2me | solution 1 for ProbabilityTheory.exists_tendsto_of_mem_holderSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:34:17.181756+00:00
-- url     : https://prove2.me/submissions/fd42276e-c8a4-4017-8ec5-8544a779a1c0

import Definitions.hex_5c.hex_0a.Def_SourceProof_24a06a6c44c4d195f4284f3c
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

theorem solution [CompleteSpace E]
    (hT : HasCoveringExponent U c d) (hU : IsOpen U)
    (hp_pos : 0 < p) (hβ_pos : 0 < β)
    {T' : Set T} (hT'_dense : Dense T') {ω : Ω} (hω : ω ∈ holderSet X T' p β U)
    (t : T) (htU : t ∈ U) :
    ∃ c, Tendsto (fun t' : T' ↦ X t' ω) (comap Subtype.val (𝓝 t)) (𝓝 c) := by
  exact Prove2MeSourceProof.h_24a06a6c44c4d195f4284f3c (p := p) (β := β) hT hU hp_pos hβ_pos hT'_dense hω t htU
