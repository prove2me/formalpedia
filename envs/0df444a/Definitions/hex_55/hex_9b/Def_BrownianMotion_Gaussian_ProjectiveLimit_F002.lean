-- Prove2me | Definitions.hex_55.hex_9b.Def_BrownianMotion_Gaussian_ProjectiveLimit_F002
-- name    : BrownianMotion_Gaussian_ProjectiveLimit_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:21:04.26425+00:00
-- url     : https://prove2.me/theorems/559bd85a-1c00-52bf-afd3-4558843968a3
-- title:
--   BrownianMotion definitions: Projective Limit
-- statement:
--   This module preserves the definitions and supporting declarations in the Projective Limit development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L93-L97

import Definitions.hex_b9.hex_4d.Def_BrownianMotion_Gaussian_ProjectiveLimit_F001
import Definitions.hex_5c.hex_01.Def_SourceProof_6b8cc341b10b8c37e93bd238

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

instance isGaussian_gaussianProjectiveFamily (I : Finset ℝ≥0) :
    IsGaussian (gaussianProjectiveFamily I) := by
  unfold gaussianProjectiveFamily
  rw [_root_.Prove2MeSourceProof.h_6b8cc341b10b8c37e93bd238]
  infer_instance
end ProbabilityTheory


