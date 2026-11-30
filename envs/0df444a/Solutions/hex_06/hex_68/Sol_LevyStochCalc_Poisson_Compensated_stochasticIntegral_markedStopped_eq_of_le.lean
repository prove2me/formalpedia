-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.stochasticIntegral_markedStopped_eq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:56:00.27224+00:00
-- url     : https://prove2.me/submissions/d8fac8d3-20e9-440b-aee1-bff2cbec125c

import Definitions.hex_54.hex_c3.Def_SourceProof_d125007308283836842bb087

import Theorems.hex_26.hex_7f.Thm_LevyStochCalc_Brownian_Ito_eventually_gridStop_lt
import Theorems.hex_0b.hex_9a.Thm_LevyStochCalc_Poisson_Compensated_measurable_markedStopped
import Theorems.hex_59.hex_67.Thm_LevyStochCalc_Poisson_Compensated_markedProgressivelyMeasurable_markedStopped
import Definitions.hex_f8.hex_a9.Def_LevyStochCalc_Ito_CompensatedLocalityWindow_F000
import Definitions.hex_53.hex_a1.Def_LevyStochCalc_Ito_CompensatedLocalityWindow_F001
import Definitions.hex_2c.hex_61.Def_SourceProof_68dd6350f3aeefa2416beba6
import Definitions.hex_ef.hex_b8.Def_SourceProof_a108b20c3c7f7ed49b14b48f
import Definitions.hex_22.hex_6c.Def_SourceProof_c420c5d06462fb990bdab16f

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Optional stopping and locality of the compensated integral

On the window `(0, t]` the integrand cut off at a stopping time of finite range is the integrand
minus, for each value the stopping time takes before `t`, the piece it carries after that value,
so its integral is the integral minus the corresponding increments; a general stopping time is
the decreasing limit of its grid approximations, whose cut-off integrands converge in energy, and
the difference isometry squeezes the integrals, so two marked integrands agreeing up to — or
strictly before — a stopping time have the same compensated integral at every time the stopping
time has not reached.

## Main definitions

* `markedCutTerm τ φ c t` — the piece of `φ` on `(c, t]` that the cut at `τ = c` removes.

## Main statements

* `stochasticIntegral_markedStopped_finiteRange` — optional stopping at a stopping time of
  finite range.
* `stochasticIntegral_markedStopped_eq_of_le` — at a time the stopping time has not reached,
  cutting the integrand off at it changes nothing.
* `stochasticIntegral_congr_of_le`, `stochasticIntegral_congr_of_lt` — integrands agreeing up
  to (respectively, strictly before) a stopping time have the same integral at every time the
  stopping time has not reached.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Poisson.Compensated

open LevyStochCalc.Brownian.Ito (indIoc indIoc_le_one hitInd abs_hitInd_le_one measurable_hitInd
  stronglyMeasurable_hitInd gridStop gridPt isStoppingTime_gridStop le_gridStop gridPt_nonneg
  gridPt_lt_of_lt gridStop_finiteRange eventually_gridStop_lt sq_nnnorm_sub_le_two_mul)

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section FiniteRange

variable (τ : Ω → WithTop ℝ) (φ : Ω → ℝ → E → ℝ)

variable {τ φ}

variable (N : PoissonRandomMeasure P ν) (hℱ : IsPoissonFiltration N ℱ)
  (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
  (hp : LevyStochCalc.Probability.MarkedProgressivelyMeasurable ℱ φ)
  (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
    (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)

end FiniteRange

section Local

variable (N : PoissonRandomMeasure P ν) (hℱ : IsPoissonFiltration N ℱ)
  {τ : Ω → WithTop ℝ}
  {φ : Ω → ℝ → E → ℝ} (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
  (hp : LevyStochCalc.Probability.MarkedProgressivelyMeasurable ℱ φ)
  (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
    (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)

include hℱ in

theorem _root_.solution (hτ : IsStoppingTime ℱ τ) {t : ℝ}
    (ht : 0 < t) :
    ∀ᵐ ω ∂P, ((t : ℝ) : WithTop ℝ) ≤ τ ω →
      stochasticIntegral N ℱ hℱ (markedStopped τ φ) (measurable_markedStopped hτ hm)
          (markedProgressivelyMeasurable_markedStopped hτ hp) (sq_int_global_markedStopped hq)
          t ω
        = stochasticIntegral N ℱ hℱ φ hm hp hq t ω := by
  first
  | exact Prove2MeSourceProof.h_d125007308283836842bb087
  | apply Prove2MeSourceProof.h_d125007308283836842bb087 <;> assumption

