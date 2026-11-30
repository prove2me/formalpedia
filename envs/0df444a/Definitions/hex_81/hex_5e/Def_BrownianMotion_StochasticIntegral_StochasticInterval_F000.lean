-- Prove2me | Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000
-- name    : BrownianMotion_StochasticIntegral_StochasticInterval_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:56:16.781147+00:00
-- url     : https://prove2.me/theorems/815e1702-5127-4b33-b272-44fce9df53fe
-- title:
--   BrownianMotion supporting definitions in StochasticInterval
-- statement:
--   BrownianMotion supporting definitions in StochasticInterval. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/StochasticInterval.lean#L53-L66

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim

/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/

/-!
# Stochastic intervals

This file defines the **stochastic intervals** `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`,
`]]σ,τ[[` and the graph `[[σ]]` (blueprint `def:stochasticInterval`), and proves
that `]]σ,τ]]` is an `ElementaryPredictableSet` for bounded stopping times on `ℕ`
(blueprint `lem:elementaryPredictableSet_stochasticInterval`, issue
<https://github.com/RemyDegenne/brownian-motion/issues/440>).

For `σ, τ : Ω → T ∪ {∞}` (modelled as `Ω → WithTop ι`) over a time domain `ι`, a
stochastic interval is the subset of `ι × Ω` cut out by comparing the time
coordinate with `σ` and `τ`. Note these are subsets of `ι × Ω`, *not* of
`WithTop ι × Ω` — the time coordinate is a genuine time.

## Main definitions

* `stochIcc`, `stochIco`, `stochIoc`, `stochIoo` — the four
  stochastic intervals `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`, `]]σ,τ[[`.
* `stochGraph` — the graph `[[σ]] = {(t, ω) | t = σ ω}`.

## Main results

* `stochIoc.exists_elementaryPredictableSet` — for stopping times `σ, τ` with
  `τ` bounded by `n` on `ℕ`, the interval `]]σ,τ]]` is an `ElementaryPredictableSet`.
  It decomposes as the finite disjoint union `⋃_{i < n} (i, i+1] × {σ ≤ i < τ}`
  of predictable rectangles, which is exactly the data of an
  `ElementaryPredictableSet`. Only `τ` need be bounded (not `σ`).
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Stochastic intervals (general time domain) -/

section Defs
variable [Preorder ι]

/-- The closed stochastic interval `[[σ, τ]] = {(t, ω) | σ ω ≤ t ≤ τ ω}`. -/
def stochIcc (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 ≤ p.1 ∧ p.1 ≤ τ p.2}
/-- The right-open stochastic interval `[[σ, τ[[ = {(t, ω) | σ ω ≤ t < τ ω}`. -/
def stochIco (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 ≤ p.1 ∧ p.1 < τ p.2}
/-- The left-open stochastic interval `]]σ, τ]] = {(t, ω) | σ ω < t ≤ τ ω}`. -/
def stochIoc (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 < p.1 ∧ p.1 ≤ τ p.2}
/-- The open stochastic interval `]]σ, τ[[ = {(t, ω) | σ ω < t < τ ω}`. -/
def stochIoo (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 < p.1 ∧ p.1 < τ p.2}
/-- The graph of a stopping time `[[σ]] = {(t, ω) | t = σ ω}`. -/
def stochGraph (σ : Ω → WithTop ι) : Set (ι × Ω) := {p | p.1 = σ p.2}
end Defs

/-! ### `]]σ,τ]]` on `ℕ`: an elementary predictable set

The blueprint decomposition `]]σ,τ]] = ⋃ₖ (k-1, k] × {σ ≤ k-1 < τ}`. We index by
the *left* endpoint `i = k - 1`, so the building blocks are
`(i, i+1] × {σ ≤ i < τ}` for `i : ℕ`. -/

namespace stochIoc

variable {𝓕 : Filtration ℕ mΩ} {σ τ : Ω → ℕ∞}

-- TODO: turn `ElementaryPredictableSet` into a predicate?

end stochIoc

end ProbabilityTheory


