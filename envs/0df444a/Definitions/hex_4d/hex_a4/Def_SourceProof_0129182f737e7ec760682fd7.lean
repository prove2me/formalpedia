-- Prove2me | Definitions.hex_4d.hex_a4.Def_SourceProof_0129182f737e7ec760682fd7
-- name    : SourceProof_0129182f737e7ec760682fd7
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T06:09:37.658577+00:00
-- url     : https://prove2.me/theorems/4da4778c-2149-499c-8d2d-4db993be4e46
-- title:
--   Source proof: continuous brownian
-- statement:
--   This module preserves the source proof of continuous brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L440-L442

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003
import Definitions.hex_46.hex_02.Def_SourceProof_1f87fd336491d2cdcdfcc218
import Definitions.hex_ce.hex_c4.Def_SourceProof_ec15ca98ca31b58b2f1479da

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

-- for blueprint

@[fun_prop]
theorem _root_.Prove2MeSourceProof.h_0129182f737e7ec760682fd7 (ω : ℝ≥0 → ℝ) : Continuous (brownian · ω) :=
  (_root_.Prove2MeSourceProof.h_1f87fd336491d2cdcdfcc218 (h := _root_.Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da)) ω
-- for blueprint

section Measure

end Measure

end ProbabilityTheory


