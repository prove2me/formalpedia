-- Prove2me | solution 1 for ProbabilityTheory.measurable_preBrownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:22:54.368439+00:00
-- url     : https://prove2.me/submissions/5326810e-2017-4e3d-9805-e23d6de0a2ee

import Definitions.hex_c1.hex_d7.Def_SourceProof_6ac8da356f75f8c0341fb491
import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

theorem solution (t : ℝ≥0) : Measurable (preBrownian t) := by
  first
  | exact Prove2MeSourceProof.h_6ac8da356f75f8c0341fb491
  | apply Prove2MeSourceProof.h_6ac8da356f75f8c0341fb491 <;> assumption
