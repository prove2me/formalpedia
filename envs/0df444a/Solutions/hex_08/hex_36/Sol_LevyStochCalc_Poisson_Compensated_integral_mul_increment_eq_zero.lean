-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.integral_mul_increment_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:04:46.776283+00:00
-- url     : https://prove2.me/submissions/5d5ba1b9-644f-4fa3-b9e2-7314b934b68f

import Definitions.hex_d6.hex_ec.Def_SourceProof_ebffe457c2736bba9661d0fd

import Definitions.hex_b8.hex_86.Def_LevyStochCalc_Poisson_PerpBridge_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The perp bridge for the compensated integral

A weight measurable before a horizon does not see the compensated integral beyond it: the
increment is a martingale increment, and conditioning on the horizon kills it. So orthogonality
to every admissible integrand over `[0, T]` extends to every admissible integrand over any
larger horizon. This is the marked counterpart of the Brownian perp bridge.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section Congr

end Congr

section Clip

namespace MarkedHorizonIntegrand

end MarkedHorizonIntegrand

end Clip

section Bridge

theorem _root_.solution (N : PoissonRandomMeasure P ν)
    (hℱ : IsPoissonFiltration N ℱ) (φ : Ω → ℝ → E → ℝ)
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hq : ∀ T' : ℝ, 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T', ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    {z : Ω → ℝ} (hz2 : MemLp z 2 P) {T t : ℝ}
    (hzm : AEStronglyMeasurable[ℱ T] z P) (hTt : T ≤ t) :
    ∫ ω, z ω * (stochasticIntegral N ℱ hℱ φ hm hp hq t ω
      - stochasticIntegral N ℱ hℱ φ hm hp hq T ω) ∂P = 0 := by
  first
  | exact Prove2MeSourceProof.h_ebffe457c2736bba9661d0fd
  | apply Prove2MeSourceProof.h_ebffe457c2736bba9661d0fd <;> assumption

