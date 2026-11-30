-- Prove2me | Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000
-- name    : BrownianMotion_StochasticIntegral_Komlos_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:24:13.944655+00:00
-- url     : https://prove2.me/theorems/36cf2131-a2af-486b-b3a9-cdfc6b1d066a
-- title:
--   BrownianMotion definitions: Komlos
-- statement:
--   This module preserves the definitions and supporting declarations in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L150-L155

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

/--
We define the `convexTail` of a sequence `x` to be the set of sequences `y` with the property that
every `y n` can be written as a convex combination of elements `x k` with `k ≥ n`.
-/
def convexTail (x : ℕ → E) : Set (ℕ → E) :=
  { y | ∀ n, y n ∈ convexHull ℝ (Set.range (fun m ↦ x (n + m))) }
end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

-- todo: check measurability hypothesis/conclusion


