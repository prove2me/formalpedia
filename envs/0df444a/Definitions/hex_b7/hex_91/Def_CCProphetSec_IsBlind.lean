-- Prove2me | Definitions.hex_b7.hex_91.Def_CCProphetSec_IsBlind
-- name    : CCProphetSec_IsBlind
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:28:16.040668+00:00
-- url     : https://prove2.me/theorems/b7911d03-b016-50bd-ab27-b1693094479d
-- title:
--   The blind algorithm defined by a quantile function, as a class
-- statement:
--   `IsBlind α` contains, on each instance $F$ and each $k$, exactly `blindRule F α`, provided $\alpha$ maps $[0,1]$ into $[0,1)$. Since $\alpha$ is fixed before the instance, `Achieves (IsBlind α) ε k` says that one quantile function works for every instance. A blind single-threshold algorithm is the case $\alpha\equiv c$.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 7

import Mathlib
import Definitions.hex_34.hex_2b.Def_CCProphetSec_AlgClass
import Definitions.hex_73.hex_69.Def_CCProphetSec_blindRule

open scoped NNReal

namespace CCProphetSec

/-- **The blind algorithm defined by a quantile function `α`, as a class.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, p. 7 (PDF 7): blind algorithms are "parametrized by a quantile function
`α : [0, 1] → [0, 1)`. Then, for every instance defined by `F_1, …, F_n`, it uses the time-based
threshold algorithm with threshold function … `τ(t) = max{x | Pr[OPT ≤ x] ≤ α(t)}`." "A
single-threshold blind algorithm is equivalent to using a constant function `α(t) = c` for all
`t ∈ [0, 1]` for some constant `c ∈ [0, 1)`."

`IsBlind α` contains, on each instance `F` and number of copies `k`, exactly the rule
`blindRule F α`, provided `α` maps `[0, 1]` into `[0, 1)`. Since `α` is fixed before the
instance, `Achieves (IsBlind α) ε k` says that one quantile function works for every instance.

**Formalization Note.** `α : ℝ → ℝ`; only its values on `[0, 1]` are constrained or used. -/
def IsBlind (α : ℝ → ℝ) : AlgClass := fun _n _k F D =>
  (∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ Set.Ico (0 : ℝ) 1) ∧ D = blindRule F α

end CCProphetSec


