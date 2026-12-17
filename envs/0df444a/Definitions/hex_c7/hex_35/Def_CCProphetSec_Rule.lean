-- Prove2me | Definitions.hex_c7.hex_35.Def_CCProphetSec_Rule
-- name    : CCProphetSec_Rule
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:58:53.127305+00:00
-- url     : https://prove2.me/theorems/c7354b48-44a3-5012-87bb-dfa9d87aeb97
-- title:
--   Online decision rules on the k-copy input
-- statement:
--   A rule $D$ assigns to each reward $e$ and each realization $x$ of the input (with $x_e=(t_e,V_e,U_e)$) a decision $D(e,x)\in\{\text{accept},\text{reject}\}$, used if the algorithm is still running when $e$ arrives. Which rules are online algorithms is a property of the class (general, activation-based, threshold).
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, pp. 6–7

import Mathlib

open scoped NNReal

namespace CCProphetSec

/-- **An online decision rule on the `k`-copy input.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, pp. 6–7 (PDF 6–7): "The algorithm ALG observes the `N` rewards according to the
continuous-time model, and needs to choose one of them in an online fashion"; upon an arrival "the
algorithm knows the time `t` …, and observes the value `V_i`, and its identity `i`".

A rule `D` says, for each reward `e` and each realization `x` of the whole input (`x e' =
(t_{e'}, V_{e'}, U_{e'})`), whether the algorithm accepts `e` if it is still running when `e`
arrives: `D e x = true` means "accept". The algorithm stops at the first arrival it accepts
(`stopTime`, `reward`).

**Formalization Note.** A rule is a bare function of the whole input; which rules are online
algorithms (decisions using only what has arrived) is a property of the class (`IsGeneral`,
`IsActivation`, `timeRule`), not of this type. -/
abbrev Rule (n k : ℕ) : Type := Fin n × Fin k → (Fin n × Fin k → ℝ × ℝ≥0 × ℝ) → Bool

end CCProphetSec


