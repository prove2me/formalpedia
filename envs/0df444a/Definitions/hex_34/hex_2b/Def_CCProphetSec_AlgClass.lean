-- Prove2me | Definitions.hex_34.hex_2b.Def_CCProphetSec_AlgClass
-- name    : CCProphetSec_AlgClass
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:15:46.83447+00:00
-- url     : https://prove2.me/theorems/342b8481-c074-5224-b2cf-5529b24f706b
-- title:
--   Classes of algorithms
-- statement:
--   A class of algorithms says, for each $n$, $k$ and instance $F$, which rules on the $k$-copy input belong to it. Membership may depend on the instance (algorithms are chosen after the instance; blind thresholds are computed from it).
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Definition 2.1, p. 6

import Mathlib
import Definitions.hex_c7.hex_35.Def_CCProphetSec_Rule

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **A class of algorithms.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Definition 2.1, p. 6 (PDF 6): "Given a class of algorithms `C` … there exists an algorithm
`ALG ∈ C`".

A class says, for every `n`, number of copies `k` and instance `F`, which rules on the `k`-copy
input are algorithms of the class.

**Formalization Note.** Membership may depend on `n`, `k` and `F`, because in Definition 2.1 the
algorithm is chosen after the instance (and a blind algorithm's thresholds are computed from `F`,
p. 7). -/
abbrev AlgClass : Type := (n k : ℕ) → (Fin n → Measure ℝ≥0) → Rule n k → Prop

end CCProphetSec


