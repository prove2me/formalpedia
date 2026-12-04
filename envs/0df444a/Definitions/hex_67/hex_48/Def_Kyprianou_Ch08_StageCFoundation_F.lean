-- Prove2me | Definitions.hex_67.hex_48.Def_Kyprianou_Ch08_StageCFoundation_F
-- name    : Kyprianou_Ch08_StageCFoundation_F
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-04T07:17:08.962153+00:00
-- url     : https://prove2.me/theorems/67482e1f-2825-597d-adc2-e8e216d17bc6
-- title:
--   Kyprianou Chapter 8 corrected Exercise 8.5 source certificate (v3)
-- statement:
--   The corrected source certificate for Exercise 8.5 of Kyprianou's Chapter 8: the conjunction of part (i) with the corrected part (ii) (`exercise8_5_ii_v3`). It is identical to `sourceCertificate_exercise8_5` except that part (ii) uses the effective drift $d = \lim_{\beta\to\infty} \psi(\beta)/\beta = \mathrm{bvDrift}(-a, \nu)$ in the bounded-variation finite-jump-mass slope, where the original uses $\mathrm{bvDrift}(a, \nu)$ and is false in general (for $X_t = 2t - \tfrac12 N_t$ it predicts slope $1$ at $q=0$; the true slope is $1/4$).
-- source:
--   Kyprianou, Fluctuations of Lévy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5; correction pattern follows the platform's source_result8_6_zero_discount_v3 and part_exercise8_5_ii_v3.

import Definitions.hex_ab.hex_91.Def_Kyprianou_Ch08_StageCFoundation_E
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- Corrected form of `sourceCertificate_exercise8_5` (Kyprianou, Chapter 8,
Exercise 8.5): the conjunction of the source parts of Exercise 8.5, with part
(ii) replaced by its corrected form `exercise8_5_ii_v3`. It is identical to
`sourceCertificate_exercise8_5` except in that one conjunct: in the
bounded-variation, finite-jump-mass case of part (ii), the denominator is
`(bvDrift (-D.triplet.drift) D.triplet.levyMeasure) ^ 2`, since the effective
drift is `d = lim_{β → ∞} ψ(β) / β = bvDrift (-a) ν` (with `a` the
Lévy–Khintchine truncation drift), as confirmed by the platform's proved
`source_result8_6_zero_discount_v3_bv_slope` and the corrected
`source_result8_6_zero_discount_v3`. The unnegated form in `exercise8_5_ii`
is false in general: for `X_t = 2t - (1/2) N_t` (`ν = δ_{-1/2}`, triplet drift
`a = 3/2`) it predicts slope `1` at `q = 0`, while the true slope is
`1 / 4 = (ν(-∞, 0) + q) / d^2`. -/
def sourceCertificate_exercise8_5_v3 : Prop :=
  exercise8_5_i ∧ exercise8_5_ii_v3

end Kyprianou.Ch08.StageB


