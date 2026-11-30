-- Prove2me | Definitions.hex_e6.hex_f8.Def_SourceProof_70cfa3fad08802248e2671ab
-- name    : SourceProof_70cfa3fad08802248e2671ab
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:50:32.044454+00:00
-- url     : https://prove2.me/theorems/e6f8a5b4-424a-4945-8115-a3f3cb287e25
-- title:
--   Source proof: prod Mk
-- statement:
--   This module preserves the source proof of prod Mk in the Indistinguishable development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/Indistinguishable.lean#L97-L99

import Definitions.hex_21.hex_5a.Def_SourceProof_74d3b7823b125c8784d7f5be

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

protected theorem _root_.Prove2MeSourceProof.h_70cfa3fad08802248e2671ab {F : Type*} {Z T : ι → Ω → F} (h1 : X ≡ᵐ[P] Y) (h2 : Z ≡ᵐ[P] T) :
    (fun t ω ↦ (X t ω, Z t ω)) ≡ᵐ[P] (fun t ω ↦ (Y t ω, T t ω)) :=
  (_root_.Prove2MeSourceProof.h_74d3b7823b125c8784d7f5be h1) h2 _
end Indistinguishable

end ProbabilityTheory


