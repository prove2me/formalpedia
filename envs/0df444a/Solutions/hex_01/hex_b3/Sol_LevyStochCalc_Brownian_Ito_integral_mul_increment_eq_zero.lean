-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.integral_mul_increment_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:08:56.866476+00:00
-- url     : https://prove2.me/submissions/210a65f5-a5d9-4a2c-9f6c-c248d1df8be1

import Definitions.hex_59.hex_e6.Def_SourceProof_21680fbb00c3cbdc68b476b2

import Definitions.hex_e9.hex_5e.Def_LevyStochCalc_Brownian_PRPPerpBridge_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# From horizon orthogonality to orthogonality against every Itô integral

A weight orthogonal to the Itô integrals of integrands supported in `[0, T]` is orthogonal to
`∫_0^t K dW` for every admissible `K` and every `t > 0`. For `t ≤ T` this is because `K` clipped
to `(0, t]` is such an integrand and its integral over the horizon is `∫_0^t K dW`; for `t > T`
the remaining increment is a martingale increment after `T`, which a weight measurable before `T`
does not see.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

theorem _root_.solution (V : LevyStochCalc.Brownian.BrownianMotion P)
    (hℱ : IsBrownianFiltration V ℱ) (K : Ω → ℝ → ℝ) (hm : Measurable (Function.uncurry K))
    (hp : Probability.ProgressivelyMeasurable ℱ K)
    (hq : ∀ T' : ℝ, 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖K ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {z : Ω → ℝ} (hz2 : MemLp z 2 P) {T t : ℝ}
    (hzm : AEStronglyMeasurable[ℱ T] z P) (hTt : T ≤ t) :
    ∫ ω, z ω * (stochasticIntegralBrownian V ℱ hℱ K hm hp hq t ω
      - stochasticIntegralBrownian V ℱ hℱ K hm hp hq T ω) ∂P = 0 := by
  first
  | exact Prove2MeSourceProof.h_21680fbb00c3cbdc68b476b2
  | apply Prove2MeSourceProof.h_21680fbb00c3cbdc68b476b2 <;> assumption

