-- Prove2me | Definitions.hex_04.hex_f3.Def_CCProphetSec_alpha41
-- name    : CCProphetSec_alpha41
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:59:03.716977+00:00
-- url     : https://prove2.me/theorems/04f335a0-73cd-56f1-b185-01165d1b58ab
-- title:
--   The quantile function α of Section 4.1
-- statement:
--   For $k$ copies, $\alpha(t)=\tfrac12$ if $t\le 2/k$ and $\alpha(t)=\frac1{tk}$ if $t>2/k$.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 4.1, p. 11

import Mathlib

namespace CCProphetSec

/-- **The quantile function `α` of Section 4.1.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 4.1, p. 11 (PDF 11): "Let `α : [0, 1] → [0, 1)` be the following quantile function:
`α(t) = 1/2` if `t ≤ 2/k`, `α(t) = 1/(tk)` if `t > 2/k`. Note that this is a valid quantile
function since `1/(tk) ∈ [0, 1)` for every `t > 2/k`."

**Formalization Note.** Depends on the number of copies `k`; defined for every real `t`. For
`k ≥ 1` and `t ∈ [0, 1]` it takes values in `(0, 1/2]`. -/
noncomputable def alpha41 (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 2 / (k : ℝ) then 1 / 2 else 1 / (t * k)

end CCProphetSec


