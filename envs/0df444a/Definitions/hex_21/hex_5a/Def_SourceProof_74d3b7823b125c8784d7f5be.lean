-- Prove2me | Definitions.hex_21.hex_5a.Def_SourceProof_74d3b7823b125c8784d7f5be
-- name    : SourceProof_74d3b7823b125c8784d7f5be
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:22:13.706668+00:00
-- url     : https://prove2.me/theorems/215afc80-77e4-48f5-83f9-5b8992412027
-- title:
--   Source proof: fun comp
-- statement:
--   This module preserves the source proof of fun comp in the Indistinguishable development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/Indistinguishable.lean#L70-L74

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

protected theorem _root_.Prove2MeSourceProof.h_74d3b7823b125c8784d7f5be {F G : Type*} {Z T : ι → Ω → F} (h1 : X ≡ᵐ[P] Y)
    (h2 : Z ≡ᵐ[P] T) (f : E → F → G) :
    (fun t ω ↦ f (X t ω) (Z t ω)) ≡ᵐ[P] (fun t ω ↦ f (Y t ω) (T t ω)) := by
  filter_upwards [h1, h2] with ω h1 h2 t
  rw [h1, h2]
end Indistinguishable

end ProbabilityTheory


