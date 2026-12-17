-- Prove2me | Definitions.hex_73.hex_69.Def_CCProphetSec_blindRule
-- name    : CCProphetSec_blindRule
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:40.969518+00:00
-- url     : https://prove2.me/theorems/7369854f-682c-599d-9dce-5c92f919c966
-- title:
--   The blind algorithm with quantile function α on an instance
-- statement:
--   The blind algorithm with quantile function $\alpha$ runs `timeRule` with $(\tau(t),u(t))=(\mathrm{blindTau}(F,\alpha(t)),\mathrm{blindTie}(F,\alpha(t)))$: the paper's $\tau(t)=\max\{x\mid\Pr[\mathrm{OPT}\le x]\le\alpha(t)\}$ applied to the tie-broken instance. Thresholds come from the original instance $F$ and are used for every copy.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 7

import Mathlib
import Definitions.hex_66.hex_b6.Def_CCProphetSec_timeRule
import Definitions.hex_66.hex_99.Def_CCProphetSec_blindTie

open scoped NNReal

namespace CCProphetSec

/-- **The blind algorithm with quantile function `α` on an instance.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, p. 7 (PDF 7): "Correa et al. [13] introduced a subclass of time-based threshold
algorithms called blind algorithms. Each such sub-class is parametrized by a quantile function
`α : [0, 1] → [0, 1)`. Then, for every instance defined by `F_1, …, F_n`, it uses the time-based
threshold algorithm with threshold function `τ : [0, 1] → R≥0` defined as
`τ(t) = max{x | Pr[OPT ≤ x] ≤ α(t)}`."

`blindRule F α = timeRule τ u` with `(τ(t), u(t)) = (blindTau F (α t), blindTie F (α t))`, the
lexicographic `max{(x, u) | Pr[OPT ≤ (x, u)] ≤ α(t)}` on the tie-broken instance.

**Formalization Note.** On instances whose `OPT` has a continuous distribution and no reward has an
atom at a threshold, this accepts exactly `V_e > τ(t_e)` with the paper's `τ`. With atoms it is the
paper's rule applied to the tie-broken (continuous) instance, as p. 8 prescribes. The thresholds are
computed from `F` (`n` rewards, no copies); on `k` copies the same thresholds are used for every
copy. -/
noncomputable def blindRule {n k : ℕ} (F : Fin n → MeasureTheory.Measure ℝ≥0) (α : ℝ → ℝ) :
    Rule n k :=
  timeRule (fun t => blindTau F (α t)) (fun t => blindTie F (α t))

end CCProphetSec


