-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.integral_stochasticIntegral_mul_compensated_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:58:52.388133+00:00
-- url     : https://prove2.me/submissions/4709bbbd-d1af-4b12-ad36-ef9e27539733

import Definitions.hex_0e.hex_26.Def_SourceProof_da55a4195e0b45ce7b0016e9

import Definitions.hex_86.hex_eb.Def_LevyStochCalc_Brownian_ItoL2CompletionApi_F002
import Definitions.hex_a4.hex_c5.Def_LevyStochCalc_Driver_CrossSimple_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The Brownian and compensated ranges are orthogonal

Both integrals are `L²` limits of elementary ones — the Brownian integral of the master
approximants, the compensated integral of the mark-step stages — and the elementary pairings all
vanish, so the pairing of the limits vanishes.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Driver

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}

namespace LevyDriver

variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

theorem _root_.solution (𝒲 : CrossWitness D ℱ) {i : Fin d}
    (hℱW : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
    (hℱN : Poisson.IsPoissonFiltration D.N ℱ)
    {H : Ω → ℝ → ℝ} (hHm : Measurable (Function.uncurry H))
    (hHp : Probability.ProgressivelyMeasurable ℱ H)
    (hHs : ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {φ : Ω → ℝ → E → ℝ} (hφm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hφp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hφs : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Brownian.Ito.stochasticIntegral (D.W.W i) ℱ (hℱW i) H hHm hHp hHs t ω
      * Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs t ω ∂P = 0 := by
  first
  | exact Prove2MeSourceProof.h_da55a4195e0b45ce7b0016e9
  | apply Prove2MeSourceProof.h_da55a4195e0b45ce7b0016e9 <;> assumption

