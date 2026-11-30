-- Prove2me | Definitions.hex_ce.hex_c4.Def_SourceProof_ec15ca98ca31b58b2f1479da
-- name    : SourceProof_ec15ca98ca31b58b2f1479da
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:53:57.157645+00:00
-- url     : https://prove2.me/theorems/cec4cec8-18df-463e-a878-7e54ee9afb6d
-- title:
--   Source proof: is Pre Brownian Real pre Brownian
-- statement:
--   This module preserves the source proof of is Pre Brownian Real pre Brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L375-L376

import Definitions.hex_91.hex_25.Def_SourceProof_3bea54e6c482988f3a9b557d
import Definitions.hex_c3.hex_aa.Def_SourceProof_99f5f3b5e269b687b728863f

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

theorem _root_.Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da : IsPreBrownianReal preBrownian gaussianLimit :=
  (_root_.Prove2MeSourceProof.h_3bea54e6c482988f3a9b557d (hX := _root_.Prove2MeSourceProof.h_99f5f3b5e269b687b728863f))
-- for blueprint

-- for blueprint

section Measure

end Measure

end ProbabilityTheory


