-- Prove2me | Definitions.hex_60.hex_ca.Def_AnonPricingLarge_orderStatCDF
-- name    : AnonPricingLarge_orderStatCDF
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:39:50.995606+00:00
-- url     : https://prove2.me/theorems/60ca7bc5-af44-53a7-86d9-96a6ae31bb12
-- title:
--   CDF $D_j(p)$ of the $j$-th order statistic
-- statement:
--   $D_j(p)$ is the CDF of the $j$-th highest value (Section 3.2): the probability that at most $j-1$ values exceed $p$,
--   $$D_j(p)=\Pr_{v\sim F}\big[\#\{i:v_i>p\}<j\big]=\sum_{0\le t\le j-1}\sum_{|W|=t}\Big(\prod_{z\notin W}F_z(p)\Big)\Big(\prod_{z\in W}(1-F_z(p))\Big)$$
--   (equation (4)) with $F_z(p)=\Pr[v_z\le p]$. It is defined for every $j$; $j=0$ gives $0$ and $j>n$ gives $1$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 3.2, p. 11; equation (4), p. 12

import Mathlib
import Definitions.hex_15.hex_c3.Def_AnonPricingLarge_profileLaw

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **CDF `D_j` of the `j`-th order statistic.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.2, p. 11: "We use `D_j(v)` to
denote the cumulative distribution function for the `j`th order statistic for any `j ∈ [k]`"; its product form
is (4), p. 12: `D_j(p) = Σ_{0≤t≤j−1} Σ_{|W|=t} (Π_{z∉W} F_z(p))·(Π_{z∈W}(1 − F_z(p)))`.

`orderStatCDF F j p = Pr_{v∼F}[#{i : v_i > p} < j]`, the probability that the `j`-th highest value is at most `p`
(at most `j − 1` values exceed `p`). With `F_i(p) = Pr[v_i ≤ p]` this is (4).

**Formalization Note.** Defined for every `j`; `j = 0` gives `0`. When `j > n` it is `1` (there is no `j`-th
value, the convention of (4)). -/
noncomputable def orderStatCDF {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (j : ℕ) (p : ℝ) : ℝ :=
  (profileLaw F {v | (Finset.univ.filter fun i => p < v i).card < j}).toReal

end AnonPricingLarge


