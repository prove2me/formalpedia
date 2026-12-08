-- Prove2me | Definitions.hex_82.hex_55.Def_Prove2MeMittagLefflerOrder
-- name    : Prove2MeMittagLefflerOrder
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:36:32.967798+00:00
-- url     : https://prove2.me/theorems/825522c6-1237-5ced-835e-63d2db2ffd47
-- title:
--   Ferreira–Simon stochastic monotonicity for normalized Mittag–Leffler laws — definitions
-- statement:
--   A positive stable law puts no mass at nonpositive values and has the Laplace transform exp(−t raised to a). The normalized tail is the mass of values whose negative a-th power divided by Gamma(1−a) exceeds the threshold.
-- source:
--   Rui A. C. Ferreira and Thomas Simon, Mittag-Leffler functions and convex ordering, Remark 7(b), https://arxiv.org/pdf/2512.04940v1#page=18

import Mathlib

namespace Prove2MeMittagLefflerOrder

def StableLaw (a : ℝ) (μ : MeasureTheory.Measure ℝ) : Prop :=
  μ (Set.Iic 0) = 0 ∧ ∀ t : ℝ, 0 ≤ t →
    (∫ x, Real.exp (-t*x) ∂μ) = Real.exp (-(t^a))

noncomputable def scaledTail (a : ℝ) (μ : MeasureTheory.Measure ℝ) (z : ℝ) : ENNReal :=
  μ {x | z < x^(-a) / Real.Gamma (1-a)}

end Prove2MeMittagLefflerOrder


