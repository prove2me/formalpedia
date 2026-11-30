-- Prove2me | Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003
-- name    : BrownianMotion_Gaussian_ProjectiveLimit_F003
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:35:28.592053+00:00
-- url     : https://prove2.me/theorems/182ea83d-ec74-4c65-be2d-87c71d6af740
-- title:
--   BrownianMotion definitions: Projective Limit
-- statement:
--   This module preserves the definitions and supporting declarations in the Projective Limit development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L180-L186

import Definitions.hex_55.hex_9b.Def_BrownianMotion_Gaussian_ProjectiveLimit_F002
import Definitions.hex_64.hex_ec.Def_SourceProof_582738e17a9391d521e60efa

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pre-Brownian motion as a projective limit

-/

@[expose] public section

open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

end L2

namespace ProbabilityTheory

variable {ι : Type*} {d : ℕ}

variable [DecidableEq ι]

noncomputable
def gaussianLimit : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit gaussianProjectiveFamily _root_.Prove2MeSourceProof.h_582738e17a9391d521e60efa
instance IsProbabilityMeasure_gaussianLimit :
    IsProbabilityMeasure gaussianLimit :=
  isProbabilityMeasure_projectiveLimit _root_.Prove2MeSourceProof.h_582738e17a9391d521e60efa
end ProbabilityTheory


