-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_preBrownian_sub
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:37:16.753797+00:00
-- url     : https://prove2.me/submissions/45c59bed-7c81-484c-a843-64ae1d8e0fa6

import Definitions.hex_6f.hex_f9.Def_SourceProof_d061a447c2463f779715114f
import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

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

theorem solution (s t : ℝ≥0) :
    HasLaw (preBrownian s - preBrownian t) (gaussianReal 0 (nndist s t)) gaussianLimit := by
  first
  | exact Prove2MeSourceProof.h_d061a447c2463f779715114f
  | apply Prove2MeSourceProof.h_d061a447c2463f779715114f <;> assumption
