-- Prove2me | Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
-- name    : AnonPricingLarge_IsValueLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:31:00.358947+00:00
-- url     : https://prove2.me/theorems/817b817e-d963-54c4-918f-ec9ab230518f
-- title:
--   Value distribution: no mass below $0$
-- statement:
--   A **value distribution** (Section 2, *Model*): agent $i$'s value $v_i\in\mathbb R_+$ is drawn from $F_i$. Formally, `IsValueLaw μ` says that the measure $\mu$ on $\mathbb R$ gives no mass to $(-\infty,0)$.
--
--   An instance is a family $F:\mathrm{Fin}\,n\to$ `ProbabilityMeasure ℝ` (being a probability measure is carried by the type) together with $\forall i,\ $`IsValueLaw (F i)`.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2 (Model), p. 4

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Value distribution.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1,
Section 2 (Model), p. 4: "for each agent `i` with value `v_i ∈ ℝ_+` … The private value `v_i` for each agent `i`
is drawn independently from the distribution `F_i`".

`IsValueLaw μ` says that the measure `μ` on `ℝ` puts no mass on the negative numbers, i.e. values lie in
`ℝ_+ = [0, ∞)`.

**Formalization Note.** Value distributions are probability measures on `ℝ`; an instance is a family
`F : Fin n → ProbabilityMeasure ℝ` (so being a probability measure is carried by the type) together with
`∀ i, IsValueLaw (F i)`. -/
def IsValueLaw (μ : Measure ℝ) : Prop := μ (Set.Iio 0) = 0

end AnonPricingLarge


