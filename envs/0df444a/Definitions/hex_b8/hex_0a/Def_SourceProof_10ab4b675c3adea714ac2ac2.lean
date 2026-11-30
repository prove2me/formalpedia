-- Prove2me | Definitions.hex_b8.hex_0a.Def_SourceProof_10ab4b675c3adea714ac2ac2
-- name    : SourceProof_10ab4b675c3adea714ac2ac2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:45:45.386148+00:00
-- url     : https://prove2.me/theorems/b80a5758-2d30-4e18-85f4-2a229db87f7c
-- title:
--   Source proof: has Law restrict gaussian Limit
-- statement:
--   This module preserves the source proof of has Law restrict gaussian Limit in the Projective Limit development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L198-L200

import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003
import Definitions.hex_9f.hex_d5.Def_SourceProof_3f6e57824cf3325d3e2b1f28
import Definitions.hex_bf.hex_28.Def_SourceProof_e31283d7cddfccef1fc25162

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

theorem _root_.Prove2MeSourceProof.h_10ab4b675c3adea714ac2ac2 {I : Finset ℝ≥0} :
    HasLaw I.restrict (gaussianProjectiveFamily I) gaussianLimit :=
  (_root_.Prove2MeSourceProof.h_e31283d7cddfccef1fc25162 (h := _root_.Prove2MeSourceProof.h_3f6e57824cf3325d3e2b1f28))
end ProbabilityTheory


