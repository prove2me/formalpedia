-- Prove2me | Definitions.hex_9f.hex_d5.Def_SourceProof_3f6e57824cf3325d3e2b1f28
-- name    : SourceProof_3f6e57824cf3325d3e2b1f28
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:41:41.205291+00:00
-- url     : https://prove2.me/theorems/9fd5796e-cd34-5b17-985b-e41fb21df335
-- title:
--   Source proof: is Projective Limit gaussian Limit
-- statement:
--   This module preserves the source proof of is Projective Limit gaussian Limit in the Projective Limit development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L188-L190

import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003
import Definitions.hex_64.hex_ec.Def_SourceProof_582738e17a9391d521e60efa
import Definitions.hex_43.hex_a0.Def_SourceProof_f3bc758975e5f4bff03d6c2a_BM8fd8dc52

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

theorem _root_.Prove2MeSourceProof.h_3f6e57824cf3325d3e2b1f28 :
    IsProjectiveLimit gaussianLimit gaussianProjectiveFamily :=
  _root_.Prove2MeSourceProof.h_f3bc758975e5f4bff03d6c2a _root_.Prove2MeSourceProof.h_582738e17a9391d521e60efa
end ProbabilityTheory


