-- Prove2me | Definitions.hex_5c.hex_92.Def_SourceProof_0f29aaba239ef0a7ac7e7510
-- name    : SourceProof_0f29aaba239ef0a7ac7e7510
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T05:36:09.50033+00:00
-- url     : https://prove2.me/theorems/5c92cbbd-42b3-549d-9d1e-13034e5da57e
-- title:
--   Source proof: brownian ae eq pre Brownian
-- statement:
--   This module preserves the source proof of brownian ae eq pre Brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L432-L434

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003
import Definitions.hex_25.hex_f0.Def_SourceProof_3c4eb3425f47951d2028e25e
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

theorem _root_.Prove2MeSourceProof.h_0f29aaba239ef0a7ac7e7510 (t : ℝ≥0) :
    brownian t =ᵐ[gaussianLimit] preBrownian t :=
  (_root_.Prove2MeSourceProof.h_3c4eb3425f47951d2028e25e (h := _root_.Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da)) t
-- for blueprint

section Measure

end Measure

end ProbabilityTheory


