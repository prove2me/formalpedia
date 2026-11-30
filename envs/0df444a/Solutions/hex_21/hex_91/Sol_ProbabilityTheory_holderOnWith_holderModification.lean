-- Prove2me | solution 1 for ProbabilityTheory.holderOnWith_holderModification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:22:50.069128+00:00
-- url     : https://prove2.me/submissions/2da6ffe5-3452-4565-950d-ea68be6a44d8

import Definitions.hex_f3.hex_08.Def_SourceProof_a1cf280bb026b516406a2c2a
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

omit [MeasurableSpace E] [BorelSpace E] in
theorem solution
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M) (hβ_pos : 0 < β) (ω : Ω) :
    ∃ C : ℝ≥0, HolderOnWith C β (holderModification X β p U · ω) U := by
  first
  | exact Prove2MeSourceProof.h_a1cf280bb026b516406a2c2a
  | apply Prove2MeSourceProof.h_a1cf280bb026b516406a2c2a <;> assumption
