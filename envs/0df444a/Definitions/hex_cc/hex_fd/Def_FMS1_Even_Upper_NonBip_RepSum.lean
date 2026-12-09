-- Prove2me | Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
-- name    : FMS1_Even_Upper_NonBip_RepSum
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:28:03.412648+00:00
-- url     : https://prove2.me/theorems/ccfdede9-0c35-5e5c-ad70-bb9c3b50783e
-- title:
--   Splicing a walk function at two repeated vertices
-- statement:
--   This bundle defines the splicing operation on walk functions used to shorten an odd walk with repeated vertices.
--
--   For $u:\mathbb N\to V$ and $i,j,k,m\in\mathbb N$, `RepSumAux.spliceFn u i j k m` is the function
--   $$t\mapsto\begin{cases}u(t), & t\le i,\\ u(j+i-t), & i<t\le i+(j-k),\\ u\bigl(t+m-(i+(j-k))\bigr), & \text{otherwise,}\end{cases}$$
--   with natural-number (truncated) subtraction. It describes the walk that runs forward $u(0),\dots,u(i)$, then, using $u(i)=u(j)$, backward $u(j),u(j-1),\dots,u(k)$, and then, using $u(k)=u(m)$, forward $u(m),u(m+1),\dots$. The definition itself does not require these equalities; they are what make the result a walk.
--
--   According to the module header, the splice is used to prove that on a shortest odd walk all repeated pairs are mirror images about one centre: if $u(p)=u(q)$ and $u(p')=u(q')$ with $p<q\le L$, $p'<q'\le L$, then $p+q=p'+q'$. Otherwise a splice produces a shorter odd walk. This feeds the description of shortest odd walks as fold walks in the even-$k$ upper bound for non-bipartite graphs.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold

/-!
# Support `evn.rep_sum`: on a shortest odd walk all repeated pairs are mirror images about one centre

If `u p = u q` (`p < q ≤ L`) and `u p' = u q'` (`p' < q' ≤ L`) on a shortest odd walk, then
`p + q = p' + q'`. (Replaces the extremal argument of Claim 6.7, l.933–966.) Cases for `p < p'`
(`evn.rep_odd` gives odd differences): disjoint `q ≤ p'`: cut both loops, an odd shorter walk; crossing
`p' < q < q'`: `u 0 … u p (= u q), u (q−1), …, u p' (= u q'), u (q'+1), …, u L` is odd and shorter; nested
`q' < q`: the pieces `u p … u p'` and `u q' … u q` join the same two vertices with lengths of equal parity,
and replacing the longer by the reverse of the shorter gives a shorter odd walk unless `p' − p = q − q'`;
`q = q'` (with `p ≠ p'`) or `p = p'` (with `q ≠ q'`) contradict `evn.rep_odd`.
-/

namespace Cycbp

universe u

namespace RepSumAux

variable {V : Type u}

/-- Walk forward `u 0 … u i`, then (since `u i = u j`) backward `u j, u (j-1), …, u k`, then (since
`u k = u m`) forward `u m, …`. -/
def spliceFn (u : ℕ → V) (i j k m : ℕ) : ℕ → V := fun t =>
  if t ≤ i then u t else if t ≤ i + (j - k) then u (j + i - t) else u (t + m - (i + (j - k)))

end RepSumAux

end Cycbp


