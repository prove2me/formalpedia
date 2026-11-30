-- Prove2me | solution 1 for ProbabilityTheory.IsKolmogorovProcess.measurableSet_holderSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:22:35.485045+00:00
-- url     : https://prove2.me/submissions/5a10dad1-6c26-4c81-9792-5ee80937d48a

import Definitions.hex_c3.hex_3b.Def_SourceProof_987074f3d9f7eaef16f529d0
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

theorem solution
    (hX : IsKolmogorovProcess X P p q M) {T' : Set T} (hT' : T'.Countable) :
    MeasurableSet (holderSet X T' p β U) := by
  first
  | exact Prove2MeSourceProof.h_987074f3d9f7eaef16f529d0
  | apply Prove2MeSourceProof.h_987074f3d9f7eaef16f529d0 <;> assumption
