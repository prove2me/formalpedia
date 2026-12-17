-- Prove2me | Definitions.hex_21.hex_a2.Def_CCProphetSec_IsCompetitionComplexity
-- name    : CCProphetSec_IsCompetitionComplexity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:52.597003+00:00
-- url     : https://prove2.me/theorems/21a24b86-cfb8-51f4-8cc2-9b5f1c7a95be
-- title:
--   Definition 2.1 — the (1 − ε)-competition complexity of a class
-- statement:
--   **Definition 2.1.** The $(1-\varepsilon)$-competition complexity of a class $C$ is the smallest positive integer $k$ such that `Achieves C ε k`. `IsCompetitionComplexity C ε k` says that $k$ is that integer: $k>0$, $k$ works, and no positive $k'<k$ works. As a predicate it asserts existence, so a bound on it is never vacuous.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Definition 2.1, pp. 6–7

import Mathlib
import Definitions.hex_63.hex_08.Def_CCProphetSec_Achieves

namespace CCProphetSec

/-- **Definition 2.1 (Competition Complexity).**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Definition 2.1, pp. 6–7 (PDF 6–7): "Given a class of algorithms `C`, and `ε ∈ [0, 1/e]`, the
`(1 − ε)`-competition complexity of class of algorithms `C` is the smallest positive integer `k`
such that for every `F ∈ Δ*`, there exists an algorithm `ALG ∈ C` such that
`E[ALG(V⃗, t⃗)] ≥ (1 − ε) · E[OPT]`."

`IsCompetitionComplexity C ε k`: `k` is the smallest positive integer with `Achieves C ε k`.

**Formalization Note.** Stated as a predicate ("`k` is the competition complexity") rather than as
`sInf` of a set of naturals, so that a statement about the competition complexity also asserts that
it exists (`sInf ∅ = 0` would make an upper bound vacuous). The theorems use `ε` in `(0, ε₀]`
for a small `ε₀`, inside the paper's range `[0, 1/e]` up to the choice of `ε₀`. -/
def IsCompetitionComplexity (C : AlgClass) (ε : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ Achieves C ε k ∧ ∀ k' : ℕ, 0 < k' → k' < k → ¬ Achieves C ε k'

end CCProphetSec


