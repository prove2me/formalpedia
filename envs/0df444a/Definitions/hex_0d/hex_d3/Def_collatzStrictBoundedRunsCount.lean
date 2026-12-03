-- Prove2me | Definitions.hex_0d.hex_d3.Def_collatzStrictBoundedRunsCount
-- name    : collatzStrictBoundedRunsCount
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T05:11:06.453487+00:00
-- url     : https://prove2.me/theorems/0dd37ca8-b62f-4a5a-88b6-21be083e2b31
-- title:
--   Letter counts $\#_A(w)$, $\#_B(w)$ of a word over the guarded Collatz maps $A$, $B$
-- statement:
--   Extends the definition bundle `collatzStrictBoundedRuns` (guarded maps $A,B$, word clock, run count). For a word $w$ over $\{A,B\}$, `countA w` $=\#_A(w)$ is the number of letters $A$ in $w$ and `countB w` $=\#_B(w)$ is the number of letters $B$, defined by recursion on the list. Since the bit clocks are $\kappa(A)=11$ and $\kappa(B)=16$, the word clock satisfies $\mathrm{wordClock}(w)=11\,\#_A(w)+16\,\#_B(w)$. The names live in the namespace `StrictBoundedRuns`.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR2.lean, sha256 3c987ef63ddc373457a58d8dd92919daee2eab8f60659487d4a005a35a8268bc (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Definitions only.

import Definitions.hex_d4.hex_84.Def_collatzStrictBoundedRuns

namespace StrictBoundedRuns

def countA : List Letter → ℕ
  | [] => 0
  | .A :: w => countA w + 1
  | .B :: w => countA w

def countB : List Letter → ℕ
  | [] => 0
  | .A :: w => countB w
  | .B :: w => countB w + 1

end StrictBoundedRuns


