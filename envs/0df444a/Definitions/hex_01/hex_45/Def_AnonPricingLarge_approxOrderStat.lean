-- Prove2me | Definitions.hex_01.hex_45.Def_AnonPricingLarge_approxOrderStat
-- name    : AnonPricingLarge_approxOrderStat
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:53:33.68514+00:00
-- url     : https://prove2.me/theorems/0145ddf5-72eb-58e2-9dc1-a528461700df
-- title:
--   Approximate order statistic $\widehat D_j(p)$
-- statement:
--   $$\widehat D_j(p)=D_1(p)\cdot\sum_{0\le t\le j-1}\frac{1}{t!}\big(-\ln D_1(p)\big)^t,$$
--   and $\widehat D_j(p)=0$ when $D_1(p)=0$ (footnote 3). This is the CDF at $j-1$ of a Poisson law with mean $-\ln D_1(p)$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 3.2 and footnote 3, p. 12

import Mathlib
import Definitions.hex_60.hex_ca.Def_AnonPricingLarge_orderStatCDF

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Approximate `j`-th order statistic `D̂_j`.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.2, p. 12: "We defined the
approximate `j`th order statistic as `D̂_j(p) = D_1(p) · Σ_{0≤t≤j−1} (1/t!)(−ln D_1(p))^t`", footnote 3: "If
`D_1(p) = 0`, we define `D̂_j(p) = 0`."

**Formalization Note.** Footnote 3 is the `if` branch; `ln` is the natural logarithm. -/
noncomputable def approxOrderStat {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (j : ℕ) (p : ℝ) : ℝ :=
  if orderStatCDF F 1 p = 0 then 0
  else orderStatCDF F 1 p *
    ∑ t ∈ Finset.range j, (-Real.log (orderStatCDF F 1 p)) ^ t / (Nat.factorial t : ℝ)

end AnonPricingLarge


