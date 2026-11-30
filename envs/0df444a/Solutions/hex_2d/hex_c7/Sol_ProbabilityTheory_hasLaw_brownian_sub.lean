-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_brownian_sub
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:37:11.893197+00:00
-- url     : https://prove2.me/submissions/379a492b-6a77-4d01-bf62-ef59b5d87ae6

import Definitions.hex_ff.hex_31.Def_SourceProof_202115d17665eb096f418438
import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003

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

-- for blueprint

-- for blueprint

theorem solution {s t : ℝ≥0} :
    HasLaw (brownian s - brownian t) (gaussianReal 0 (nndist s t)) gaussianLimit := by
  first
  | exact Prove2MeSourceProof.h_202115d17665eb096f418438
  | apply Prove2MeSourceProof.h_202115d17665eb096f418438 <;> assumption
