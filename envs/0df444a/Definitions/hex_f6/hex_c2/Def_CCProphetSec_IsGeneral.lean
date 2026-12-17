-- Prove2me | Definitions.hex_f6.hex_c2.Def_CCProphetSec_IsGeneral
-- name    : CCProphetSec_IsGeneral
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:54.148953+00:00
-- url     : https://prove2.me/theorems/f6c2f738-9bb2-526f-a62f-26c56e98ab5d
-- title:
--   General (adaptive, randomized, non-anticipating) online algorithms
-- statement:
--   A rule $D$ is a **general algorithm** if every decision $D(e,\cdot)$ is measurable and **non-anticipating**: whenever two inputs give $e$ the same arrival time and agree (identity, time, value, mark) on every reward that has arrived by then in either input, the decision at $e$ is the same. The decision may use the whole history (the set of rewards that arrived so far, their times and values, the current one included) and the marks of arrived rewards as private randomness (one uniform seed generates any private randomness); it may depend on $n$, $k$ and $F$.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 7

import Mathlib
import Definitions.hex_34.hex_2b.Def_CCProphetSec_AlgClass

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **General (adaptive, randomized, non-anticipating) online algorithms.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, "Classes of Algorithms", p. 7 (PDF 7): "General algorithms: Algorithms that can
base their decisions on all available information, including, most importantly, the set of rewards
that arrived so far." On an arrival "the algorithm knows the time `t` …, and observes the value
`V_i`, and its identity `i`" (p. 6); the output may be random (p. 6).

A rule `D` is a general algorithm when
1. each decision `D e` is a measurable function of the input, and
2. it is **non-anticipating**: the decision at reward `e` depends only on what has arrived by time
   `t_e` — if two inputs `x, y` give `e` the same arrival time and agree on every reward that
   has arrived by then in either of them (identity, time, value and mark), then `D e x = D e y`.

**Formalization Note.**
* The history at `t_e` includes the current reward `e` (its identity, time and value) and the
  identities, times and values of all earlier arrivals, so adaptive decisions that use "the set of
  rewards that arrived so far" are allowed; nothing about future arrivals is visible.
* Private randomness: the algorithm sees the mark `U_{e'} ~ Unif[0,1]` of every reward that has
  arrived, independent of all values and times. The first arrival's mark is a uniform seed,
  independent of `(V⃗, t⃗)`, available at the first decision, and every later decision may use it; a
  single uniform seed generates any private randomness on a standard Borel space, so this is the
  paper's class of randomized algorithms.
* The algorithm knows `n`, `k` and `F`: the class may contain a different rule for each instance
  (`Achieves` chooses the rule after `F`). The instance argument is not used by the predicate. -/
def IsGeneral : AlgClass := fun n k _F D =>
  (∀ e, Measurable (D e)) ∧
    ∀ (e : Fin n × Fin k) (x y : Fin n × Fin k → ℝ × ℝ≥0 × ℝ), (x e).1 = (y e).1 →
      (∀ e', (x e').1 ≤ (x e).1 ∨ (y e').1 ≤ (y e).1 → x e' = y e') → D e x = D e y

end CCProphetSec


