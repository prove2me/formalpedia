-- Prove2me | Definitions.hex_0b.hex_55.Def_CCProphetSec_IsActivation
-- name    : CCProphetSec_IsActivation
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:49.412495+00:00
-- url     : https://prove2.me/theorems/0b55d95b-c2e6-55e8-9e09-95e5359b6ead
-- title:
--   Activation-based algorithms
-- statement:
--   A rule is **activation-based** if there are measurable activation functions $g_e(v,t)\in[0,1]$ ($g^v_{i,j}(t)$ in the paper) such that reward $e$ is accepted iff $U_e<g_e(V_e,t_e)$: it is activated with probability $g_e(V_e,t_e)$ independently of everything else, and the first activated reward is returned.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 7

import Mathlib
import Definitions.hex_34.hex_2b.Def_CCProphetSec_AlgClass

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Activation-based algorithms.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, "Classes of Algorithms", p. 7 (PDF 7): "Such an algorithm is defined by activation
functions `g^v_{i,j} : [0, 1] → [0, 1]` parameterized by `i ∈ [n]`, `j ∈ [k]` and `v` in the support
of reward `V_{i,j}`, where `g^v_{i,j}` maps a time `t ∈ [0, 1]` to a probability of activating reward
`V_{i,j}` when it realizes to have a value of `v` and arrives at time `t`. The algorithm returns the
first reward that is activated."

`D` is activation-based when there are `g e v t ∈ [0, 1]` (`g e v t` is the paper's
`g^v_{i,j}(t)` for `e = (i, j)`) with `D e x = true` exactly when `U_e < g e V_e t_e`.

**Formalization Note.**
* Reward `e` is activated with probability `g e V_e t_e`, independently of everything else, by
  comparing its own mark `U_e ~ Unif[0,1]` with the activation probability.
* `g e` is defined for every value `v ≥ 0` and time `t ∈ ℝ`; values outside the support and times
  outside `[0, 1]` have probability zero. `g e` is jointly measurable in `(v, t)` (needed for the
  expectation; the paper's activation functions are measurable in every use). -/
def IsActivation : AlgClass := fun n k _F D =>
  ∃ g : Fin n × Fin k → ℝ≥0 → ℝ → ℝ,
    (∀ e, Measurable fun p : ℝ≥0 × ℝ => g e p.1 p.2) ∧
    (∀ e v t, g e v t ∈ Set.Icc (0 : ℝ) 1) ∧
    D = fun e x => decide ((x e).2.2 < g e (x e).2.1 (x e).1)

end CCProphetSec


