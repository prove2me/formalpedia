-- Prove2me | Definitions.hex_a8.hex_90.Def_SourceProof_e2a98a63ecea76237982f3db
-- name    : SourceProof_e2a98a63ecea76237982f3db
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:31:38.724302+00:00
-- url     : https://prove2.me/theorems/a8900805-c422-5bfb-8659-903ec96f73e4
-- title:
--   Source proof: rfl
-- statement:
--   This module preserves the source proof of rfl in the Indistinguishable development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/Indistinguishable.lean#L52-L52

import Definitions.hex_b4.hex_0c.Def_SourceProof_e93926090bb3421c9001fd77

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Indistinguishability of processes

In Mathlib, `E`-valued stochastic processes over a probability space `Ω` and indexed by a type `ι`
are represented as a family of `E`-valued random variables `X : ι → Ω → E` rather than as an
`ι → E`-valued random variable, following the convention on paper.

Two stochastic processes are said to be *indistinguishable* if they are almost everywhere equal
as `ι → E`-valued random variable, i.e. `(fun ω t ↦ X t ω) =ᵐ[P] (fun ω t ↦ Y t ω)`. This spelling
creates a lot of friction when manipulating indistinguishable processes, making it harder to use
for instance the `gcongr` tactic.

In this file we introduce a predicate `Indistinguishable P X Y`, denoted `X ≡ᵐ[P] Y`, which states
that `∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω`. The symbol `≡` can be typed with `\==`.

The recommended spelling for `Indistinguishable` in names is `indist`.

-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y Z : ι → Ω → E}

namespace Indistinguishable

protected theorem _root_.Prove2MeSourceProof.h_e2a98a63ecea76237982f3db : X ≡ᵐ[P] X := by rfl
end Indistinguishable

end ProbabilityTheory


