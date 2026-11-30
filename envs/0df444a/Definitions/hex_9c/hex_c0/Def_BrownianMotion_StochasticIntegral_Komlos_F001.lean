-- Prove2me | Definitions.hex_9c.hex_c0.Def_BrownianMotion_StochasticIntegral_Komlos_F001
-- name    : BrownianMotion_StochasticIntegral_Komlos_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:24:42.879809+00:00
-- url     : https://prove2.me/theorems/9cc0d024-bb45-4edb-8405-f74b4b35d235
-- title:
--   BrownianMotion definitions: Komlos
-- statement:
--   This module preserves the definitions and supporting declarations in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L218-L222

import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000
import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/

@[expose] public section

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `komlosFormula x cw k n` is the convex combination of the stage-`k` vectors `x k m`,
weighted by `iteratedComb cw k n`. It is the sequence whose convergence is
established at each stage of the Komlós construction. -/
noncomputable def komlosFormula (x : ℕ → ℕ → E) (cw : ℕ → ℕ → StdSimplex ℝ ℕ) (k i n : ℕ) : E :=
  (iteratedComb cw k n).weights.sum (fun m cwm ↦ cwm • x i m)
variable [CompleteSpace E]

open StdSimplex

-- todo: check measurability hypothesis/conclusion


