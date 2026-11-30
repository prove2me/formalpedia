-- Prove2me | Definitions.hex_c1.hex_d7.Def_SourceProof_6ac8da356f75f8c0341fb491
-- name    : SourceProof_6ac8da356f75f8c0341fb491
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:19:04.118475+00:00
-- url     : https://prove2.me/theorems/c1d70323-6b46-4a99-8fb6-558b93136665
-- title:
--   Source proof: measurable pre Brownian
-- statement:
--   This module preserves the source proof of measurable pre Brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L366-L369

import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/

@[expose] public section

open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

@[fun_prop]
theorem _root_.Prove2MeSourceProof.h_6ac8da356f75f8c0341fb491 (t : ℝ≥0) : Measurable (preBrownian t) := by
  unfold ProbabilityTheory.preBrownian
  fun_prop
-- for blueprint

-- for blueprint

section Measure

end Measure

end ProbabilityTheory


