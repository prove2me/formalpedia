-- Prove2me | Definitions.hex_8c.hex_88.Def_SourceProof_e95e8e626a4f88c77ca80590
-- name    : SourceProof_e95e8e626a4f88c77ca80590
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T05:39:37.284372+00:00
-- url     : https://prove2.me/theorems/8c88842f-ac29-4553-8bb9-df54aab0975c
-- title:
--   Source proof: measurable brownian
-- statement:
--   This module preserves the source proof of measurable brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L428-L430

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003
import Definitions.hex_bb.hex_ec.Def_SourceProof_02d3eda6330f64de13fba2e1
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
theorem _root_.Prove2MeSourceProof.h_e95e8e626a4f88c77ca80590 (t : ℝ≥0) : Measurable (brownian t) :=
  (_root_.Prove2MeSourceProof.h_02d3eda6330f64de13fba2e1 (h := _root_.Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da)) t
-- for blueprint

section Measure

end Measure

end ProbabilityTheory


