-- Prove2me | Definitions.hex_e6.hex_67.Def_SourceProof_7be8f6c16d4e97d51082b39d
-- name    : SourceProof_7be8f6c16d4e97d51082b39d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T06:34:21.073103+00:00
-- url     : https://prove2.me/theorems/e6673571-73b9-5005-8322-3b11b2543aef
-- title:
--   Source proof: is Brownian Real brownian
-- statement:
--   This module preserves the source proof of is Brownian Real brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L444-L445

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003
import Definitions.hex_62.hex_54.Def_SourceProof_61f65f04a2b49a80876eeb1e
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

theorem _root_.Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d : IsBrownianReal brownian gaussianLimit :=
  (_root_.Prove2MeSourceProof.h_61f65f04a2b49a80876eeb1e (h := _root_.Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da))
-- for blueprint

section Measure

end Measure

end ProbabilityTheory


