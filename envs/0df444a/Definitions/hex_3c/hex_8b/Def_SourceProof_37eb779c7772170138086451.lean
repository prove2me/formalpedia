-- Prove2me | Definitions.hex_3c.hex_8b.Def_SourceProof_37eb779c7772170138086451
-- name    : SourceProof_37eb779c7772170138086451
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:22:23.431921+00:00
-- url     : https://prove2.me/theorems/3c8b1ab9-d827-50cf-aea7-9571181871df
-- title:
--   Source proof: mem stoch Ico
-- statement:
--   This module preserves the source proof of mem stoch Ico in the Stochastic Interval development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/StochasticInterval.lean#L71-L72

import Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000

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

@[simp] theorem _root_.Prove2MeSourceProof.h_37eb779c7772170138086451 {σ τ : Ω → WithTop ι} {t : ι} {ω : Ω} :
    (t, ω) ∈ stochIco σ τ ↔ σ ω ≤ t ∧ t < τ ω := Iff.rfl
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


