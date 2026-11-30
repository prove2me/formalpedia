-- Prove2me | Definitions.hex_23.hex_89.Def_SourceProof_4a9b239e53ad8f8a45b491f1_BM8fd8dc52
-- name    : SourceProof_4a9b239e53ad8f8a45b491f1_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:22:49.035805+00:00
-- url     : https://prove2.me/theorems/238980e7-89f7-4327-8690-07bb883e1089
-- title:
--   Source proof: ae eq
-- statement:
--   This module preserves the source proof of ae eq in the Indistinguishable development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/Indistinguishable.lean#L101-L104

import Definitions.hex_b1.hex_25.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F000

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

protected theorem _root_.Prove2MeSourceProof.h_4a9b239e53ad8f8a45b491f1 (h : X ≡ᵐ[P] Y) : (fun ω t ↦ X t ω) =ᵐ[P] (fun ω t ↦ Y t ω) := by
  filter_upwards [h] with ω h
  ext
  rw [h]
end Indistinguishable

end ProbabilityTheory


