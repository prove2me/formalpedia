-- Prove2me | Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
-- name    : BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:36:56.933745+00:00
-- url     : https://prove2.me/theorems/41c2c1a1-9a4c-4867-acb2-f407a3353c3a
-- title:
--   BrownianMotion definitions: Indistinguishable
-- statement:
--   This module preserves the definitions and supporting declarations in the Indistinguishable development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/Indistinguishable.lean#L76-L95

import Definitions.hex_b1.hex_25.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F000
import Definitions.hex_6b.hex_3f.Def_SourceProof_2857b3dac142c3cdc2dc3d0e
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

@[to_additive (attr := to_fun, gcongr)]
protected lemma inv [Inv E] (h : X ≡ᵐ[P] Y) :
    X⁻¹ ≡ᵐ[P] Y⁻¹ := (_root_.Prove2MeSourceProof.h_2857b3dac142c3cdc2dc3d0e h) _
@[to_additive (attr := to_fun, gcongr)]
protected lemma mul [Mul E] {Z T : ι → Ω → E} (h1 : X ≡ᵐ[P] Y) (h2 : Z ≡ᵐ[P] T) :
    X * Z ≡ᵐ[P] Y * T := (_root_.Prove2MeSourceProof.h_74d3b7823b125c8784d7f5be h1) h2 _
@[to_additive (attr := to_fun, gcongr)]
protected lemma div [Div E] {Z T : ι → Ω → E} (h1 : X ≡ᵐ[P] Y) (h2 : Z ≡ᵐ[P] T) :
    X / Z ≡ᵐ[P] Y / T := (_root_.Prove2MeSourceProof.h_74d3b7823b125c8784d7f5be h1) h2 _
@[to_additive (attr := to_fun, gcongr)]
protected lemma smul {F : Type*} {Z T : ι → Ω → F} [SMul F E] (h1 : X ≡ᵐ[P] Y)
    (h2 : Z ≡ᵐ[P] T) :
    Z • X ≡ᵐ[P] T • Y := (_root_.Prove2MeSourceProof.h_74d3b7823b125c8784d7f5be h2) h1 _
@[to_additive (attr := to_fun, gcongr)]
protected lemma const_smul {F : Type*} [SMul F E] {c : F} (h : X ≡ᵐ[P] Y) :
    c • X ≡ᵐ[P] c • Y := (_root_.Prove2MeSourceProof.h_2857b3dac142c3cdc2dc3d0e h) _
end Indistinguishable

end ProbabilityTheory


