-- Prove2me | Definitions.hex_cd.hex_71.Def_SourceProof_51aca6dd1e52e83edc140068
-- name    : SourceProof_51aca6dd1e52e83edc140068
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T07:01:19.02225+00:00
-- url     : https://prove2.me/theorems/cd712063-da95-4eb6-a250-8e220a6c030f
-- title:
--   Source proof: covariance brownian
-- statement:
--   This module preserves the source proof of covariance brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L479-L480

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

theorem _root_.Prove2MeSourceProof.h_51aca6dd1e52e83edc140068 (s t : ℝ≥0) : cov[brownian s, brownian t; gaussianLimit] = min s t :=
    _root_.Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d.covariance_eval s t
section Measure

end Measure

end ProbabilityTheory


