-- Prove2me | solution 1 for ProbabilityTheory.Indistinguishable.prodMk
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:47:26.39728+00:00
-- url     : https://prove2.me/submissions/5355a5da-6f42-4694-8dd1-3694bfd47b8c

import Definitions.hex_e6.hex_f8.Def_SourceProof_70cfa3fad08802248e2671ab

import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002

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

theorem solution {F : Type*} {Z T : ι → Ω → F} (h1 : X ≡ᵐ[P] Y) (h2 : Z ≡ᵐ[P] T) :
    (fun t ω ↦ (X t ω, Z t ω)) ≡ᵐ[P] (fun t ω ↦ (Y t ω, T t ω)) := by
  first
  | exact Prove2MeSourceProof.h_70cfa3fad08802248e2671ab
  | apply Prove2MeSourceProof.h_70cfa3fad08802248e2671ab <;> assumption

