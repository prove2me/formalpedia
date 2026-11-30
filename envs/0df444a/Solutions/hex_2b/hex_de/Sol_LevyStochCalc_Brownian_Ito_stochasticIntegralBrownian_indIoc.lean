-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_indIoc
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:17:10.229258+00:00
-- url     : https://prove2.me/submissions/7afc410b-b509-42b7-a179-7cc7afbeb364

import Definitions.hex_88.hex_67.Def_SourceProof_969e6fb8eb30320c0ccbf403

import Definitions.hex_93.hex_fc.Def_LevyStochCalc_Brownian_ItoIncrement_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The Itô integral of an indicator is a Brownian increment

The integrand `1_{(a, b]}` is simple, so its `L²` Itô integral up to a time `t` is the elementary
integral `W_{b ∧ t} − W_{a ∧ t}`.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

section Indicator

variable {P : Measure Ω} [IsProbabilityMeasure P] (W : LevyStochCalc.Brownian.BrownianMotion P)
  (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsBrownianFiltration W ℱ)

include hℱ in

theorem _root_.solution {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hm : Measurable (Function.uncurry (indIoc Ω a b)))
    (hp : Probability.ProgressivelyMeasurable ℱ (indIoc Ω a b))
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖indIoc Ω a b ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    stochasticIntegralBrownian W ℱ hℱ (indIoc Ω a b) hm hp hq t
      =ᵐ[P] fun ω => W.W (min b t) ω - W.W (min a t) ω := by
  first
  | exact Prove2MeSourceProof.h_969e6fb8eb30320c0ccbf403
  | apply Prove2MeSourceProof.h_969e6fb8eb30320c0ccbf403 <;> assumption

