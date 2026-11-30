-- Prove2me | Definitions.hex_ac.hex_1f.Def_SourceProof_3845a5851d96579ed4e7c90a
-- name    : SourceProof_3845a5851d96579ed4e7c90a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T07:02:02.215132+00:00
-- url     : https://prove2.me/theorems/ac1f3ebf-3cef-4dec-be98-0c5833f093e3
-- title:
--   Source proof: has Indep Increments brownian
-- statement:
--   This module preserves the source proof of has Indep Increments brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L482-L483

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003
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

theorem _root_.Prove2MeSourceProof.h_3845a5851d96579ed4e7c90a : HasIndepIncrements brownian gaussianLimit :=
  _root_.Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d.hasIndepIncrements
section Measure

end Measure

end ProbabilityTheory


