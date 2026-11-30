-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.measurable_markedStopped
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-20T21:19:22.11665+00:00
-- url     : https://prove2.me/submissions/5dc98d3d-7246-4d51-a2bf-abb1eaf376c2

import Definitions.hex_6c.hex_55.Def_LevyStochCalc_Ito_CompensatedLocalityCutoff_F000
import Theorems.hex_26.hex_7f.Thm_LevyStochCalc_Brownian_Ito_eventually_gridStop_lt
import Theorems.hex_61.hex_76.Thm_LevyStochCalc_Brownian_Ito_gridStopAux_eq
import Theorems.hex_c8.hex_03.Thm_LevyStochCalc_Brownian_Ito_stochasticIntegralBrownian_congr_of_le
import Theorems.hex_01.hex_eb.Thm_LevyStochCalc_Brownian_Ito_stochasticIntegralBrownian_congr_of_pos
import Theorems.hex_e6.hex_3e.Thm_LevyStochCalc_Brownian_Ito_stochasticIntegralBrownian_stopped_eq_of_le
import Theorems.hex_3c.hex_f2.Thm_LevyStochCalc_Ito_countable_setOf_pos_ne_of_cadlag
import Theorems.hex_a8.hex_16.Thm_LevyStochCalc_Poisson_Compensated_MarkedHorizonIntegrand_integral_mulLeft
import Theorems.hex_05.hex_fd.Thm_LevyStochCalc_Poisson_Compensated_markedProgressivelyMeasurable_mul_of_vanishing
import Theorems.hex_8c.hex_bc.Thm_LevyStochCalc_Poisson_Compensated_stochasticIntegral_ae_zero_of_vanishing
import Theorems.hex_b8.hex_1a.Thm_LevyStochCalc_Poisson_Compensated_stochasticIntegral_congr_ae
import Theorems.hex_8f.hex_c8.Thm_LevyStochCalc_Probability_measurableSet_stoppedSet
import Mathlib.Algebra.Notation.Indicator
import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The marked integrand cut off at a stopping time

The marked process `markedStopped τ φ`, which agrees with `φ` at the times a stopping time `τ`
has not passed and vanishes afterwards, is dominated pointwise by `φ` and inherits from it joint
measurability, marked progressive measurability and finite energy; those three admissibility
properties transport along an equality of marked integrands and are stable under differences.

## Main definitions

* `markedStopped τ φ` — the marked process `φ` cut off at the stopping time `τ`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section MarkedStopped

variable (τ : Ω → WithTop ℝ) (φ : Ω → ℝ → E → ℝ)

variable {τ φ}


theorem _root_.solution (hτ : IsStoppingTime ℱ τ)
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2) :
    Measurable fun p : Ω × ℝ × E => markedStopped τ φ p.1 p.2.1 p.2.2 := by
  set S : Set (Ω × ℝ × E) := {p | (p.1, p.2.1) ∈ LevyStochCalc.Probability.stoppedSet τ}
    with hS
  have hfun : (fun p : Ω × ℝ × E => markedStopped τ φ p.1 p.2.1 p.2.2)
      = S.indicator fun p => φ p.1 p.2.1 p.2.2 := by
    funext p
    by_cases hp : ((p.2.1 : ℝ) : WithTop ℝ) ≤ τ p.1
    · rw [Set.indicator_of_mem (show p ∈ S from hp)]
      exact if_pos hp
    · rw [Set.indicator_of_notMem (show p ∉ S from hp)]
      exact if_neg hp
  rw [hfun]
  exact hm.indicator ((LevyStochCalc.Probability.measurableSet_stoppedSet hτ).preimage
    (measurable_fst.prodMk measurable_snd.fst))
end MarkedStopped

section Transport

variable {φ ψ : Ω → ℝ → E → ℝ}

end Transport

end LevyStochCalc.Poisson.Compensated
