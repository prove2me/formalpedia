-- Prove2me | Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
-- name    : AnonPricingLarge_OPT
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:47.361991+00:00
-- url     : https://prove2.me/theorems/d6ba8a7b-fe24-5265-a489-383a318f8639
-- title:
--   Optimal revenue $\mathrm{OPT}(F)$ over IC, IR $k$-unit mechanisms
-- statement:
--   $$\mathrm{OPT}(F)=\max_{M\text{ is IC, IR}}M(F),$$
--   where $M(F)=\mathbb E_{v\sim F}\big[\sum_ip_i(v)\big]$ is the expected revenue (Section 2). `OPT k F` is the supremum in $[0,\infty]$ over all feasible IC and IR $k$-unit mechanisms. The null mechanism is feasible with revenue $0$, so negative revenues (sent to $0$ by `ENNReal.ofReal`) do not affect the supremum.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2, p. 5

import Mathlib
import Definitions.hex_fc.hex_49.Def_AnonPricingLarge_Mechanism
import Definitions.hex_15.hex_c3.Def_AnonPricingLarge_profileLaw
import Definitions.hex_f6.hex_7a.Def_AnonPricingLarge_IsFeasibleBIC

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Optimal revenue `OPT(F)`.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1,
Section 2, p. 5: "Given any incentive compatible and individually rational mechanism `M`, we use `M(F)` to
denote the expected revenue of `M` given distribution `F`. We denote the optimal revenue as
`OPT(F) = max_{M is IC, IR} M(F)`." The principal's objective is "the total revenue `Σ_i p_i`" (p. 4).

`OPT k F` is the supremum, over all feasible IC and IR `k`-unit mechanisms, of the expected total payment
`E_{v∼F}[Σ_i p_i(v)]`.

**Formalization Note.** `max` is read as a supremum in `[0, ∞]`. The null mechanism (no allocation, no
payment) is feasible, IC and IR with revenue `0`, so the supremum is at least `0` and `ENNReal.ofReal`, which
sends negative revenues to `0`, does not change it. The value is `⊤` when revenue is unbounded. -/
noncomputable def OPT {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ⨆ (M : Mechanism n) (_ : IsFeasibleBIC k F M),
    ENNReal.ofReal (∫ v, ∑ i, M.pay v i ∂(profileLaw F))

end AnonPricingLarge


