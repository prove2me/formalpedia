-- Prove2me | Definitions.hex_b4.hex_a2.Def_AnonPricingLarge_IsTriangular
-- name    : AnonPricingLarge_IsTriangular
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:40:52.326472+00:00
-- url     : https://prove2.me/theorems/b4a25503-9b01-50f8-bef9-ff487f168c31
-- title:
--   Triangular value distribution
-- statement:
--   A measure is **triangular** (Definition 4) if it equals $\mathrm{Tri}_{r^*,q^*}$ for some $r^*>0$ and $q^*\in[0,1]$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Definition 4, p. 8

import Mathlib
import Definitions.hex_01.hex_75.Def_AnonPricingLarge_triLaw

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Triangular value distribution.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Definition 4, p. 8: a triangular distribution is
`Tri_{r*,q*}` for some `q* ∈ [0, 1]` and `r* > 0`.

`IsTriangular μ` says `μ = triLaw r q` for some `r > 0` and `q ∈ [0, 1]`. -/
def IsTriangular (μ : Measure ℝ) : Prop :=
  ∃ r q : ℝ, 0 < r ∧ 0 ≤ q ∧ q ≤ 1 ∧ μ = triLaw r q

end AnonPricingLarge


