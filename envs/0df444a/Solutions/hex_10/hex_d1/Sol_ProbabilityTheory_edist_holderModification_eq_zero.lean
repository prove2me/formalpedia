-- Prove2me | solution 1 for ProbabilityTheory.edist_holderModification_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:17:12.14232+00:00
-- url     : https://prove2.me/submissions/703de492-df17-4bad-a230-e1bbd1710210

import Definitions.hex_6f.hex_a0.Def_SourceProof_d0610ef3e63e39666bef18e9
import Definitions.hex_1f.hex_9e.Def_BrownianMotion_Continuity_KolmogorovChentsov_F001_BM8fd8dc52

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

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
theorem solution (hT : HasCoveringExponent U c d) (hU : IsOpen U)
    [DecidablePred (· ∈ U)]
    (hX : IsKolmogorovProcess X P p q M) (hβ_pos : 0 < β)
    (t' : denseCountable T) (ht'U : ↑t' ∈ U)
    {ω : Ω} (hω : ω ∈ holderSet X (denseCountable T) p β U) :
    edist (holderModification X β p U t' ω) (X t' ω) = 0 := by
  first
  | exact Prove2MeSourceProof.h_d0610ef3e63e39666bef18e9
  | apply Prove2MeSourceProof.h_d0610ef3e63e39666bef18e9 <;> assumption
