-- Prove2me | Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
-- name    : AnonPricingLarge_rho
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:05:57.532927+00:00
-- url     : https://prove2.me/theorems/918a7cf4-e323-5fbf-9acf-f4a96e4132e1
-- title:
--   The large-market worst-case ratio $\rho(k)=\lim_{\varepsilon\to0}\Gamma(k,\varepsilon)$
-- statement:
--   $$\rho(k)=\inf_{\varepsilon\in(0,1]}\Gamma(k,\varepsilon),$$
--   the worst-case ratio of anonymous pricing to the optimal revenue over quasi-regular $\varepsilon$-large $k$-unit instances in the limit $\varepsilon\to0$ (Sections 2–3). Since an $\varepsilon$-large market is $\varepsilon'$-large for every $\varepsilon'\ge\varepsilon$, $\Gamma(k,\cdot)$ is non-decreasing and the limit is the infimum. In Sections 3.3–3.4 the paper writes this quantity as $\mathrm{OPT}(F^*(k))$, the optimal revenue of the worst case under the normalization $\mathrm{AP}=1$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2, p. 6; Section 3, p. 6; Theorem 1

import Mathlib
import Definitions.hex_61.hex_69.Def_AnonPricingLarge_worstRatio

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **The large-market worst-case ratio `ρ(k)`.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 2, p. 6: "In this paper, we focus
on the large market assumption, where we consider an `ε`-large market in the limit of `ε → 0`"; Section 3, p. 6:
"we maintain the quasi-regularity assumption on value distributions together with the `ε`-large market
condition …, considering the limiting case as `ε → 0`"; Theorem 1, p. 6.

`rho k = inf_{ε ∈ (0,1]} worstRatio k ε`, the `ε → 0` limit of the worst-case `OPT/AP` ratio over quasi-regular
`ε`-large `k`-unit instances.

**Formalization Note.** An `ε`-large market is `ε'`-large for every `ε' ≥ ε`, so `worstRatio k` is non-decreasing
in `ε` and its limit as `ε → 0⁺` is its infimum over `(0, 1]`. The value lies in `[0, ∞]`. In Sections 3.3–3.4
the paper writes this quantity as `OPT(F*(k))`, the optimal revenue of the worst case under `AP = 1`. -/
noncomputable def rho (k : ℕ) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε ∧ ε ≤ 1), worstRatio k ε

end AnonPricingLarge


