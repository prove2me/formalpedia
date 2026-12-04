-- Prove2me | Definitions.hex_ab.hex_91.Def_Kyprianou_Ch08_StageCFoundation_E
-- name    : Kyprianou_Ch08_StageCFoundation_E
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-03T10:25:12.268726+00:00
-- url     : https://prove2.me/theorems/ab91fef0-9e52-5697-a39c-6cb667997eea
-- title:
--   Kyprianou Chapter 8 corrected Exercise 8.5(ii) (v3)
-- statement:
--   The corrected form of Exercise 8.5(ii) of Kyprianou's Chapter 8: the limiting slope of the $q$-scale function $W^{(q)}$ at the origin, case by case in the Lévy triplet. It is identical to `exercise8_5_ii` except in the bounded-variation case with finitely many jumps, where the squared drift in the denominator is the effective drift $d = \lim_{\beta\to\infty} \psi(\beta)/\beta = \mathrm{bvDrift}(-a, \nu)$ rather than $\mathrm{bvDrift}(a, \nu)$ ($a$ the Lévy–Khintchine truncation drift). The unnegated version is false in general: for $X_t = 2t - \tfrac12 N_t$ it predicts slope $1$ at $q=0$, while the true slope is $1/4$.
-- source:
--   Kyprianou, Fluctuations of Lévy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); cf. Theorem 8.7 on W^{(q)}(0) and W^{(q)'}(0+). Correction pattern follows the platform's source_result8_6_zero_discount_v3.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- Corrected form of `exercise8_5_ii` (Kyprianou, Chapter 8, Exercise 8.5(ii)):
the behaviour of the difference quotient `(W q h - W q 0) / h` as `h ↓ 0`.
It is identical to `exercise8_5_ii` except in the bounded-variation,
finite-jump-mass case, where the denominator is
`(bvDrift (-D.triplet.drift) D.triplet.levyMeasure) ^ 2`: the effective drift of
a bounded-variation spectrally negative Lévy process is
`d = lim_{β → ∞} ψ(β) / β = bvDrift (-a) ν` (with `a` the Lévy–Khintchine
truncation drift), as confirmed by the platform's proved
`source_result8_6_zero_discount_v3_bv_slope` and the corrected
`source_result8_6_zero_discount_v3`. The unnegated form in `exercise8_5_ii`
is false in general: for `X_t = 2t - (1/2) N_t` (`ν = δ_{-1/2}`, triplet drift
`a = 3/2`) it predicts slope `1` at `q = 0`, while `W^{(0)}(x) = (1/2) e^{x/2}`
on `[0, 1/2)` gives slope `1 / 4 = (ν(-∞, 0) + q) / d^2`. -/
def exercise8_5_ii_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ q : ℝ, 0 ≤ q →
      (¬ HasBoundedVariationTriplet
        D.gaussianCoefficient D.triplet.levyMeasure →
        (0 < D.gaussianCoefficient ^ 2 →
          HasExtendedRightSlope (W q)
            (((2 / D.gaussianCoefficient ^ 2 : ℝ) : EReal))) ∧
        (D.gaussianCoefficient = 0 →
          HasExtendedRightSlope (W q) (⊤ : EReal))) ∧
      (HasBoundedVariationTriplet
        D.gaussianCoefficient D.triplet.levyMeasure →
        (D.triplet.levyMeasure (Set.Iio (0 : ℝ)) < ⊤ →
          HasExtendedRightSlope (W q)
            ((((D.triplet.levyMeasure (Set.Iio (0 : ℝ))).toReal + q) /
              (bvDrift (-D.triplet.drift) D.triplet.levyMeasure) ^ 2 : ℝ))) ∧
        (D.triplet.levyMeasure (Set.Iio (0 : ℝ)) = ⊤ →
          HasExtendedRightSlope (W q) (⊤ : EReal)))

end Kyprianou.Ch08.StageB


