-- Prove2me | Definitions.hex_1d.hex_77.Def_CCProphetSec_IsSingleThreshold
-- name    : CCProphetSec_IsSingleThreshold
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:48.081006+00:00
-- url     : https://prove2.me/theorems/1d7713ba-c582-598c-88c9-478ec00033d5
-- title:
--   Single-threshold algorithms
-- statement:
--   The class of rules `timeRule` with a constant threshold $\tau\ge0$ and a constant tie-breaking level $u$: return the first value exceeding $\tau$ (ties $V=\tau$ accepted iff the mark exceeds $u$).
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 7

import Mathlib
import Definitions.hex_34.hex_2b.Def_CCProphetSec_AlgClass
import Definitions.hex_66.hex_b6.Def_CCProphetSec_timeRule

open scoped NNReal

namespace CCProphetSec

/-- **Single-threshold algorithms.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, "Classes of Algorithms", p. 7 (PDF 7): "Single-threshold algorithms: Given a
threshold `τ ∈ R≥0`, `ALG_τ` is the algorithm that returns the first value exceeding `τ`."

The class of rules `timeRule` with a constant threshold `τ` and a constant tie-breaking level `u`.

**Formalization Note.** Ties `V = τ` are broken by the mark: accept iff `U > u` (p. 8,
"randomization to break ties"); `u = 1` is the paper's literal "first value exceeding `τ`". -/
def IsSingleThreshold : AlgClass := fun _n _k _F D =>
  ∃ (τ : ℝ≥0) (u : ℝ), D = timeRule (fun _ => τ) (fun _ => u)

end CCProphetSec


