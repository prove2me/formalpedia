-- Prove2me | solution 1 for ProbabilityTheory.Indistinguishable.trans
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:17:27.411606+00:00
-- url     : https://prove2.me/submissions/f6e13bbe-eb27-4e0d-94ce-5df42eb59fe7

import Definitions.hex_5c.hex_db.Def_SourceProof_73c70764ff89ea6093f75bd8_BM8fd8dc52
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

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y Z : ι → Ω → E}

open ProbabilityTheory.Indistinguishable

theorem solution (h1 : X ≡ᵐ[P] Y) (h2 : Y ≡ᵐ[P] Z) : X ≡ᵐ[P] Z := by
  first
  | exact Prove2MeSourceProof.h_73c70764ff89ea6093f75bd8
  | apply Prove2MeSourceProof.h_73c70764ff89ea6093f75bd8 <;> assumption
