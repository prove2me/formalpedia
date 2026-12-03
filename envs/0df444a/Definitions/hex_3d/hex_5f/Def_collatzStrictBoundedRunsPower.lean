-- Prove2me | Definitions.hex_3d.hex_5f.Def_collatzStrictBoundedRunsPower
-- name    : collatzStrictBoundedRunsPower
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T05:34:43.519653+00:00
-- url     : https://prove2.me/theorems/3d5fe5f3-2ba8-565b-a58b-7219c102931d
-- title:
--   The $m$-fold power $V^m$ of a word over the guarded Collatz maps $A$, $B$
-- statement:
--   Extends the definition bundle `collatzStrictBoundedRuns` (guarded maps $A,B$, guards, word clock, `walk`). For a word $V$ over $\{A,B\}$ and $m\in\mathbb{N}$, `wordPower V m` is the concatenation $V^m=VV\cdots V$ of $m$ copies of $V$ (the empty word for $m=0$), defined by recursion on $m$ as $V^{m+1}=V\,V^{m}$. The name lives in the namespace `StrictBoundedRuns`.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR8.lean, sha256 dbed48fc0b33d7c6ee27b8f34600044c78771ff84e109ffce25071683d07c75d (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Definitions only.

import Definitions.hex_d4.hex_84.Def_collatzStrictBoundedRuns

namespace StrictBoundedRuns

def wordPower (V : List Letter) : ℕ → List Letter
  | 0 => []
  | m + 1 => V ++ wordPower V m

end StrictBoundedRuns


