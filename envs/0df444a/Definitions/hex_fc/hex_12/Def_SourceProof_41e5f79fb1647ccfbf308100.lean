-- Prove2me | Definitions.hex_fc.hex_12.Def_SourceProof_41e5f79fb1647ccfbf308100
-- name    : SourceProof_41e5f79fb1647ccfbf308100
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T07:01:47.544477+00:00
-- url     : https://prove2.me/theorems/fc1266d9-8444-4f2d-8d64-4b2d12b5def5
-- title:
--   Source proof: is Gaussian Process brownian
-- statement:
--   This module preserves the source proof of is Gaussian Process brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L448-L449

import Definitions.hex_e6.hex_67.Def_SourceProof_7be8f6c16d4e97d51082b39d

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

-- for blueprint
theorem _root_.Prove2MeSourceProof.h_41e5f79fb1647ccfbf308100 : IsGaussianProcess brownian gaussianLimit :=
  _root_.Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d.toIsPreBrownianReal.isGaussianProcess
section Measure

end Measure

end ProbabilityTheory


