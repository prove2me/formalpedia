-- Prove2me | Definitions.hex_10.hex_d9.Def_BrownianMotion_Gaussian_ProjectiveLimit_F000_BM8fd8dc52
-- name    : BrownianMotion_Gaussian_ProjectiveLimit_F000_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:13:07.034048+00:00
-- url     : https://prove2.me/theorems/10d9be0d-4a2e-5576-8891-9c5f02a99fa0
-- title:
--   BrownianMotion definitions: Projective Limit
-- statement:
--   This module preserves the definitions and supporting declarations in the Projective Limit development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L45-L45

import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Definitions.hex_7d.hex_6d.Def_BrownianMotion_P2MCompat_Mathlib_MeasureTheory_Constructions_KolmogorovExtension_F001
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.NNReal.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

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

def brownianCovMatrix (I : Finset ℝ≥0) : Matrix I I ℝ := Matrix.of fun s t ↦ min s.1 t.1
variable [DecidableEq ι]

end ProbabilityTheory


