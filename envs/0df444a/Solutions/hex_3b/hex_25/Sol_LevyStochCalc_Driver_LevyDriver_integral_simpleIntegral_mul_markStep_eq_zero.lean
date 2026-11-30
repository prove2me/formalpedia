-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.integral_simpleIntegral_mul_markStep_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:58:57.038653+00:00
-- url     : https://prove2.me/submissions/5b764d92-1a9e-4cd6-b866-9ed6bf82a1a1

import Definitions.hex_8c.hex_73.Def_SourceProof_c2c9076a38412c13902a9f97

import Definitions.hex_a4.hex_c5.Def_LevyStochCalc_Driver_CrossSimple_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Elementary integrals against the two drivers are orthogonal

An elementary Brownian integral and the compensated integral of a mark-step integrand expand
into finite sums of cross terms, one for each pair of cells. Clamping a cell to a running time
either collapses it, killing the term, or leaves its left endpoint alone, where the coefficient
is measurable; so every term has zero mean and the pairing vanishes at any pair of times.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LevyStochCalc.Driver

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}

namespace LevyDriver

open Brownian.Multidim.MultidimBrownianMotion (min_eq_or_lt_min)

variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

theorem _root_.solution (𝒲 : CrossWitness D ℱ) {i : Fin d}
    {TH : ℝ} (H : Brownian.Ito.SimplePredictable Ω TH)
    (hH : ∀ a : Fin H.N, StronglyMeasurable[ℱ (H.partition a.castSucc)] (H.ξ a))
    {g : Poisson.Compensated.TimeGrid} (G : Poisson.Compensated.MarkStep Ω E ν g)
    (hG : G.Adapted ℱ) (t t' : ℝ) :
    ∫ ω, Brownian.Ito.simpleIntegral (D.W.W i) H t ω * G.integral D.N t' ω ∂P = 0 := by
  first
  | exact Prove2MeSourceProof.h_c2c9076a38412c13902a9f97
  | apply Prove2MeSourceProof.h_c2c9076a38412c13902a9f97 <;> assumption

