-- Prove2me | Definitions.hex_66.hex_b6.Def_CCProphetSec_timeRule
-- name    : CCProphetSec_timeRule
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:16:08.703243+00:00
-- url     : https://prove2.me/theorems/66b6369c-3111-57df-beed-0ab74fff5212
-- title:
--   Time-based threshold rule ALG_τ with randomized tie-breaking
-- statement:
--   For a threshold function $\tau$ and a tie-breaking level $u$, `timeRule τ u` accepts reward $e$ arriving at $t=t_e$ iff $(V_e,U_e)>(\tau(t),u(t))$ lexicographically, i.e. $V_e>\tau(t)$, or $V_e=\tau(t)$ and $U_e>u(t)$. With $u\equiv1$ this is the paper's $\mathrm{ALG}_\tau$ ("the first value satisfying $V_{i,j}>\tau(t_{i,j})$"), since $U_e\le1$ a.s.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, pp. 7–8

import Mathlib
import Definitions.hex_c7.hex_35.Def_CCProphetSec_Rule

open scoped NNReal

namespace CCProphetSec

/-- **The time-based threshold rule `ALG_τ`, with randomized tie-breaking.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, p. 7 (PDF 7): "Given a threshold function that maps times to thresholds
`τ : [0, 1] → R≥0`, `ALG_τ` is the algorithm that returns the first value satisfying
`V_{i,j} > τ(t_{i,j})`." p. 8: "we assume for devising our positive results that all of the
distributions are continuous. This assumption can be made without loss by allowing the algorithms to
use randomization to break ties".

`timeRule τ u` accepts reward `e` arriving at `t = t_e` exactly when
`(V_e, U_e) > (τ(t), u(t))` in the lexicographic order, i.e. `V_e > τ(t)`, or `V_e = τ(t)` and
`U_e > u(t)`; the algorithm returns the first accepted reward.

**Formalization Note.**
* Randomized tie-breaking is the standard device the paper cites: each value `V_e` is replaced by
  the pair `(V_e, U_e)` with an independent uniform mark, which makes every distribution
  continuous for the lexicographic order. With `u ≡ 1` the rule is the paper's deterministic
  `ALG_τ` ("`V > τ(t)`"), since `U_e ≤ 1` almost surely.
* `τ` and `u` are defined on all of `ℝ`; only their values on `[0, 1]` (the arrival times) matter. -/
noncomputable def timeRule {n k : ℕ} (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) : Rule n k := fun e x => by
  classical
  exact decide (τ (x e).1 < (x e).2.1 ∨ ((x e).2.1 = τ (x e).1 ∧ u (x e).1 < (x e).2.2))

end CCProphetSec


