-- Prove2me | Definitions.hex_56.hex_65.Def_CCProphetSec_stopTime
-- name    : CCProphetSec_stopTime
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:15:40.644212+00:00
-- url     : https://prove2.me/theorems/56655280-7f88-5b24-bcfa-616bae9c5ba5
-- title:
--   The stopping time T of a rule (T = 1 if nothing is selected)
-- statement:
--   $T(x)$ is the smallest arrival time $t_e$ over the rewards $e$ that $D$ accepts on $x$, and $T=1$ if $D$ accepts none (p. 8). Ties in arrival times have probability zero.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 8

import Mathlib
import Definitions.hex_c7.hex_35.Def_CCProphetSec_Rule

open scoped NNReal

namespace CCProphetSec

/-- **The stopping time `T` of a rule.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, p. 8 (PDF 8): "Given some algorithm ALG, we denote by `T` the stopping time of ALG,
where if the algorithm does not select a value, then `T = 1`."

`stopTime D x` is the earliest arrival time `t_e` among the rewards `e` that `D` accepts on
`x`, and `1` if `D` accepts none.

**Formalization Note.** Rewards are processed in increasing order of arrival time, so the first
accepted reward in arrival order is the one with the smallest arrival time among the accepted ones.
Equal arrival times have probability zero (p. 8: "we will assume for simplicity that all the arrival
times … are different"). -/
noncomputable def stopTime {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) : ℝ :=
  if h : (Finset.univ.filter fun e => D e x = true).Nonempty then
    (Finset.univ.filter fun e => D e x = true).inf' h fun e => (x e).1
  else 1

end CCProphetSec


