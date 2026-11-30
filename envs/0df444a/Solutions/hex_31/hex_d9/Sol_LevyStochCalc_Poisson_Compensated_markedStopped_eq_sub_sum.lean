-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.markedStopped_eq_sub_sum
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:03:12.042211+00:00
-- url     : https://prove2.me/submissions/dbfb34eb-e09a-4fa3-9d42-11becd3ab6a5

import Definitions.hex_90.hex_96.Def_SourceProof_e083995b3996f253464d63f5

import Definitions.hex_59.hex_15.Def_LevyStochCalc_Brownian_ItoLocality_F001
import Definitions.hex_93.hex_fc.Def_LevyStochCalc_Brownian_ItoIncrement_F000
import Definitions.hex_e5.hex_e7.Def_LevyStochCalc_Brownian_ItoOptionalStopping_F000
import Definitions.hex_72.hex_7f.Def_LevyStochCalc_Ito_CompensatedLocalityStopping_F000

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
  gridPt_lt_of_lt gridStop_finiteRange  sq_nnnorm_sub_le_two_mul)

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section FiniteRange

variable (τ : Ω → WithTop ℝ) (φ : Ω → ℝ → E → ℝ)

omit [MeasurableSpace E] in

theorem _root_.solution {t : ℝ} (J : Finset ℝ)
    (hJ0 : ∀ c ∈ J, 0 ≤ c) (hJt : ∀ c ∈ J, c < t)
    (hτJ : ∀ ω, (∃ c ∈ J, τ ω = ((c : ℝ) : WithTop ℝ))
      ∨ ((t : ℝ) : WithTop ℝ) ≤ τ ω) :
    (fun ω s e => indIoc Ω 0 t ω s * markedStopped τ φ ω s e)
      = fun ω s e => indIoc Ω 0 t ω s * φ ω s e
        - ∑ c ∈ J, markedCutTerm τ φ c t ω s e := by
  first
  | exact Prove2MeSourceProof.h_e083995b3996f253464d63f5
  | apply Prove2MeSourceProof.h_e083995b3996f253464d63f5 <;> assumption

