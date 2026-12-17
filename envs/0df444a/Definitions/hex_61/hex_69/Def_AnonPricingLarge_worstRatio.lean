-- Prove2me | Definitions.hex_61.hex_69.Def_AnonPricingLarge_worstRatio
-- name    : AnonPricingLarge_worstRatio
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:33.167671+00:00
-- url     : https://prove2.me/theorems/6169e87d-1e0c-5a0a-afa5-703a7aea2205
-- title:
--   Worst-case ratio $\Gamma(k,\varepsilon)$ over $\varepsilon$-large quasi-regular instances
-- statement:
--   $$\Gamma(k,\varepsilon)=\sup\Big\{\frac{\mathrm{OPT}_k(F)}{\mathrm{AP}_k(F)}\Big\},$$
--   the supremum (in $[0,\infty]$) over every number of agents $n$ and every family $F_1,\dots,F_n$ of quasi-regular value distributions that is an $\varepsilon$-large market for $k$ units and satisfies $0<\mathrm{AP}_k(F)$ and $\mathrm{OPT}_k(F)<\infty$ (the quantity $\max_F\mathrm{OPT}(F)/\mathrm{AP}(F)$ of Theorem 1 at a fixed $\varepsilon$).
--
--   The nondegeneracy conditions exclude the undefined ratios $\cdot/0$ and $\infty/\infty$. Quasi-regularity is the published density-free form.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Theorem 1 and Definitions 2–3, p. 6

import Mathlib
import Definitions.hex_c2.hex_de.Def_QuerySampleRev_Supplement_IsQuasiRegular
import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
import Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP
import Definitions.hex_3a.hex_bb.Def_AnonPricingLarge_IsEpsLarge

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Worst-case ratio `Γ(k, ε)` over `ε`-large quasi-regular instances.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Theorem 1, p. 6:
"For quasi-regular distributions that satisfy the large market assumption, the worst-case approximation ratio of
anonymous pricing to the optimal revenue is `max_F OPT(F)/AP(F)`"; Definitions 2 and 3, p. 6.

`worstRatio k ε` is the supremum of `OPT_k(F)/AP_k(F)` over all finite instances: every number of agents `n`, and
every family `F_1, …, F_n` of value distributions on `[0, ∞)` that are quasi-regular
(`QuerySampleRev.Supplement.IsQuasiRegular`), form an `ε`-large market for `k` units, and satisfy
`0 < AP_k(F)` and `OPT_k(F) < ∞`.

**Formalization Note.** `max_F` is a supremum in `[0, ∞]`. The ratio is undefined when `AP(F) = 0` (every value
is `0` almost surely) and is `∞/∞` when `OPT(F) = ∞`; those instances are excluded (a nondegeneracy condition).
Quasi-regularity is the density-free form `p ↦ (Pr[v ≥ p]⁻¹ − 1)/p` non-decreasing on `p > 0`, which for a law with
a density is Definition 2's `ϕ^CE(v) = E[ϕ(v̂) | v̂ ≤ v] = −v(1 − F(v))/F(v)` weakly increasing. -/
noncomputable def worstRatio (k : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ)
    (_ : (∀ i, IsValueLaw (F i : Measure ℝ)) ∧
      (∀ i, QuerySampleRev.Supplement.IsQuasiRegular (F i : Measure ℝ)) ∧
      IsEpsLarge k ε F ∧ 0 < AP k F ∧ OPT k F < ⊤),
    OPT k F / AP k F

end AnonPricingLarge


