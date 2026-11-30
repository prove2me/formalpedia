-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.isPoissonFiltration
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:32:20.605302+00:00
-- url     : https://prove2.me/submissions/e86b421c-a922-41ca-8ed7-832cf82dde7e

import Definitions.hex_11.hex_cc.Def_SourceProof_98d5b80f0fbd482e08c8d6f3

import Definitions.hex_70.hex_1e.Def_LevyStochCalc_Driver_Joint_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The joint filtration of an independent Brownian motion and Poisson random measure

A `LevyDriver` is a `d`-dimensional Brownian motion `W` and a Poisson random measure `N` on one
probability space, with `σ(W)` independent of `σ(N)`. Its joint natural filtration
`(⨆ i, ℱ^{Wⁱ}) ⊔ ℱ^N` is one for which every coordinate `Wⁱ` is a Brownian motion and `N` a
Poisson random measure (`LevyDriver.isBrownianFiltration`, `LevyDriver.isPoissonFiltration`):
the increments of `Wⁱ` after `s` are independent of `ℱ^{Wⁱ} s`, and the rest of the joint
filtration at time `s` is independent of `σ(Wⁱ)` altogether, so the join stays independent
(`indep_sup_left_of_indep`); likewise for the future counts of `N`.
-/

open MeasureTheory ProbabilityTheory

namespace LevyStochCalc.Driver

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}

namespace LevyDriver

variable (D : LevyDriver.{u, v, w} P d ν)

theorem _root_.solution : Poisson.IsPoissonFiltration D.N D.filtration := by
  first
  | exact Prove2MeSourceProof.h_98d5b80f0fbd482e08c8d6f3
  | apply Prove2MeSourceProof.h_98d5b80f0fbd482e08c8d6f3 <;> assumption

