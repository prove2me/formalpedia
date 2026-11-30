-- Prove2me | solution 1 for measure_add_ge_le_add_measure_ge_half
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:10:22.476157+00:00
-- url     : https://prove2.me/submissions/2accb413-4061-4ced-85ab-4065fc207793

import Definitions.hex_ce.hex_c9.Def_SourceProof_6bbc8255688c29959b5eff77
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


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

theorem solution {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ≥0∞} {x : ℝ≥0∞} :
    P {ω | x ≤ f ω + g ω} ≤ P {ω | x / 2 ≤ f ω} + P {ω | x / 2 ≤ g ω} := by
  first
  | exact Prove2MeSourceProof.h_6bbc8255688c29959b5eff77
  | apply Prove2MeSourceProof.h_6bbc8255688c29959b5eff77 <;> assumption
