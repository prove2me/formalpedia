-- Prove2me | Definitions.hex_be.hex_d6.Def_SourceProof_9bcdb2d04a6b7ab1cd69041c
-- name    : SourceProof_9bcdb2d04a6b7ab1cd69041c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:21:08.557046+00:00
-- url     : https://prove2.me/theorems/bed6c3c2-7c31-59f9-84fb-390e286e888e
-- title:
--   Source proof: measure Preserving equiv multivariate Gaussian
-- statement:
--   This module preserves the source proof of measure Preserving equiv multivariate Gaussian in the Projective Limit development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L70-L74

import Definitions.hex_b9.hex_4d.Def_BrownianMotion_Gaussian_ProjectiveLimit_F001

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

theorem _root_.Prove2MeSourceProof.h_9bcdb2d04a6b7ab1cd69041c (I : Finset ℝ≥0) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      (multivariateGaussian 0 (brownianCovMatrix I)) (gaussianProjectiveFamily I) where
  measurable := by fun_prop
  map_eq := rfl
end ProbabilityTheory


