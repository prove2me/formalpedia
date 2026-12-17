-- Prove2me | Definitions.hex_25.hex_6d.Def_CCProphetSec_inputLaw
-- name    : CCProphetSec_inputLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:15:00.464303+00:00
-- url     : https://prove2.me/theorems/256d10c4-f03c-5652-b719-05e2e3ea398d
-- title:
--   The k-copy input law: times, values and marks
-- statement:
--   An instance is $n$ and distributions $F_1,\dots,F_n$ on $[0,\infty)$ (`F : Fin n → Measure ℝ≥0`, 0-based). With $k$ copies, each reward $e=(i,j)\in[n]\times[k]$ carries an arrival time $t_e\sim\mathrm{Unif}[0,1]$, a value $V_e\sim F_i$ and a mark $U_e\sim\mathrm{Unif}[0,1]$; all $3nk$ coordinates are independent. `inputLaw n k F` is this product law.
--
--   The mark is the per-reward randomness used to break ties (p. 8) and the private randomness of general algorithms; it is independent of $(\vec V,\vec t)$.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, Competition Complexity, p. 6

import Mathlib
import Definitions.hex_81.hex_4a.Def_CCProphetSec_unif01

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **The input law with `k` copies** (the competition-complexity setting).

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, "Competition Complexity", p. 6 (PDF 6): "we consider algorithms that observe a
sequence of `N = n·k` independent random rewards `V_{i,j}` for `i ∈ [n]`, `j ∈ [k]`. Each such
variable `V_{i,j}` is distributed independently from `F_i`, and is associated with an arrival time
`t_{i,j}` distributed uniformly from the interval `[0, 1]`."

An instance is `n` and laws `F : Fin n → Measure ℝ≥0` (distributions on the non-negative reals).
Reward `e = (i, j) : Fin n × Fin k` (reward `i` of the instance, copy `j`) carries a triple
`(t_e, V_e, U_e)`: its arrival time `t_e ~ Unif[0,1]`, its value `V_e ~ F i` and a mark
`U_e ~ Unif[0,1]`, all `3·n·k` coordinates independent.

**Formalization Note.**
* Indices are 0-based (`Fin n`, `Fin k`).
* The mark `U_e` is the per-reward randomness the paper uses "to break ties" (p. 8: continuity
  "can be made without loss by allowing the algorithms to use randomization to break ties"), and
  the source of private randomness of general algorithms (see `IsGeneral`). It is independent of
  all values and times, so it does not change the law of `(V⃗, t⃗)`.
* No condition is put on `F` here; the theorems take every `F i` to be a probability measure. -/
noncomputable def inputLaw (n k : ℕ) (F : Fin n → Measure ℝ≥0) :
    Measure (Fin n × Fin k → ℝ × ℝ≥0 × ℝ) :=
  Measure.pi fun e : Fin n × Fin k => unif01.prod ((F e.1).prod unif01)

end CCProphetSec


