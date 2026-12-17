-- Prove2me | Definitions.hex_9c.hex_29.Def_CCProphetSec_IsTimeThreshold
-- name    : CCProphetSec_IsTimeThreshold
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:09.073661+00:00
-- url     : https://prove2.me/theorems/9c2912aa-73fa-5937-b50a-ac9f657bcb21
-- title:
--   Time-based threshold algorithms
-- statement:
--   The class of rules `timeRule τ u` with measurable $\tau:\mathbb R\to\mathbb R_{\ge0}$ and $u:\mathbb R\to\mathbb R$ (only $t\in[0,1]$ matters). Ties are broken by the reward's mark, as p. 8 prescribes for the positive results.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 7

import Mathlib
import Definitions.hex_34.hex_2b.Def_CCProphetSec_AlgClass
import Definitions.hex_66.hex_b6.Def_CCProphetSec_timeRule

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Time-based threshold algorithms.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, "Classes of Algorithms", p. 7 (PDF 7): "Time-based threshold algorithms: Given a
threshold function that maps times to thresholds `τ : [0, 1] → R≥0`, `ALG_τ` is the algorithm that
returns the first value satisfying `V_{i,j} > τ(t_{i,j})`."

The class of rules `timeRule τ u` for a threshold function `τ` and a tie-breaking level `u`.

**Formalization Note.**
* Ties `V = τ(t)` are broken by the mark: accept iff `U > u(t)` (p. 8, "randomization to break
  ties"); `u ≡ 1` is the paper's literal `ALG_τ`.
* `τ` and `u` are measurable (so that `E[ALG_τ]` is the expectation of a random variable); the
  paper's threshold functions are measurable in every use. -/
def IsTimeThreshold : AlgClass := fun _n _k _F D =>
  ∃ (τ : ℝ → ℝ≥0) (u : ℝ → ℝ), Measurable τ ∧ Measurable u ∧ D = timeRule τ u

end CCProphetSec


