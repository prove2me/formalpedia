-- Prove2me | solution 1 for ProbabilityTheory.indicatorProcess_apply
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:17:27.440453+00:00
-- url     : https://prove2.me/submissions/29d81e05-920a-4b20-ad36-08954b9ee979

import Definitions.hex_19.hex_9e.Def_SourceProof_f011298829b01d4d413ab36f
import Definitions.hex_74.hex_0f.Def_BrownianMotion_Continuity_LimitModification_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → E} {c : ℝ≥0∞}
  {U : Set T}



variable {A : Set Ω} [hE : Nonempty E]

theorem solution (X : T → Ω → E) (A : Set Ω) (t : T) (ω : Ω)
    [Decidable (ω ∈ A)] :
    indicatorProcess X A t ω = if ω ∈ A then X t ω else hE.some := by
  first
  | exact Prove2MeSourceProof.h_f011298829b01d4d413ab36f
  | apply Prove2MeSourceProof.h_f011298829b01d4d413ab36f <;> assumption
