-- Prove2me | Definitions.hex_77.hex_12.Def_CCProphetSec_reward
-- name    : CCProphetSec_reward
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:44.57068+00:00
-- url     : https://prove2.me/theorems/771255b2-6ec5-56b3-a2e1-ecd3532b1af6
-- title:
--   The selected value ALG(V, t) of a rule
-- statement:
--   $\mathrm{ALG}(x)$ is the value $V_e$ of the first reward in arrival order that $D$ accepts, and $0$ if none is accepted. On the null event that several accepted rewards share the earliest time, the largest of their values is taken.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, pp. 5–6

import Mathlib
import Definitions.hex_56.hex_65.Def_CCProphetSec_stopTime

open scoped NNReal

namespace CCProphetSec

/-- **The value `ALG(V⃗, t⃗)` selected by a rule on one realization.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, pp. 5–6 (PDF 5–6): "not selecting a value is equivalent to receiving a reward of
0"; "If the algorithm selects at time `i`, the process terminates, and the algorithm's utility is
`V_{σ(i)}`".

`reward D x` is the value `V_e` of the first reward `e` (in arrival order) that `D` accepts, and
`0` if `D` accepts none.

**Formalization Note.** If several accepted rewards share the earliest arrival time (an event of
probability zero), the largest of their values is taken. The empty supremum in `ℝ≥0` is `0`. -/
noncomputable def reward {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) : ℝ≥0 := by
  classical
  exact (Finset.univ.filter fun e => D e x = true ∧ (x e).1 = stopTime D x).sup fun e => (x e).2.1

end CCProphetSec


