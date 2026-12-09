-- Prove2me | Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold
-- name    : FMS1_Even_Upper_NonBip_Fold
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:27:45.886047+00:00
-- url     : https://prove2.me/theorems/9f62de9a-534e-5f51-8b1e-40521d460943
-- title:
--   Walk functions, shortest odd walks and fold walks
-- statement:
--   This bundle defines walks as index functions and two properties of walks used in the even-$k$ upper bound for non-bipartite graphs.
--
--   1. **`WalkFn G L u`**: for a simple graph $G$ on $V$, $L\in\mathbb N$ and $u:\mathbb N\to V$, the sequence $u(0),u(1),\dots,u(L)$ is a walk of length $L$, i.e. $u(p)\sim_G u(p+1)$ for all $p<L$.
--   2. **`MinOddWalk G x y L u`**: $L$ is odd, $u$ is a walk of length $L$ with $u(0)=x$ and $u(L)=y$, and no odd walk from $x$ to $y$ is shorter: every walk function $u'$ of odd length $L'$ from $x$ to $y$ has $L\le L'$.
--   3. **`FoldWalk G u L c`**: $u$ is a walk of length $L$, and whenever two positions $p<q\le L$ carry the same vertex they are mirror images about the fold edge $u(c)\,u(c+1)$:
--   $$u(p)=u(q),\ p<q\le L\ \Longrightarrow\ p+q=2c+1 .$$
--
--   In the notation of the docstring, $\ell=c$, $\ell'=L-1-c$, $v_j=u(c-j)$ and $w_j=u(c+1+j)$; the mirror condition says that $v_j=w_{j'}$ only if $j=j'$, and that both arms $u(0),\dots,u(c)$ and $u(c+1),\dots,u(L)$ are paths. The docstring presents this as the shape of a shortest odd walk in Claim 6.7 of the paper, in position form.
--
--   These notions are used in the even-$k$ upper bound for non-bipartite graphs in the Lean proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

/-!
# Support definition `evn.fold`: walk functions, minimal odd walks, fold walks

A walk is a function `u : ℕ → V` with `u p ~ u (p+1)` for `p < L` (`WalkFn`).
`FoldWalk G u L c` (the shape of a shortest odd walk, Claim 6.7 of the paper in position form): `u` is a
walk of length `L` and two positions `p < q` carry the same vertex only if they are mirror images about the
fold edge `u c u (c+1)`, i.e. `p + q = 2c + 1`. In the paper's notation `ℓ = c`, `ℓ' = L − 1 − c`,
`v_j = u (c − j)`, `w_j = u (c + 1 + j)`; the mirror condition is "`v_j = w_{j'}` only if `j = j'`", and both
arms `u 0 … u c` and `u (c+1) … u L` are paths.
-/

namespace Cycbp

universe u

variable {V : Type u}

/-- `u 0, u 1, …, u L` is a walk of `G`. -/
def WalkFn (G : SimpleGraph V) (L : ℕ) (u : ℕ → V) : Prop :=
  ∀ p, p < L → G.Adj (u p) (u (p + 1))

/-- `u` is an odd walk of length `L` from `x` to `y`, and no odd walk from `x` to `y` is shorter. -/
structure MinOddWalk (G : SimpleGraph V) (x y : V) (L : ℕ) (u : ℕ → V) : Prop where
  odd : Odd L
  walk : WalkFn G L u
  start : u 0 = x
  stop : u L = y
  min : ∀ (L' : ℕ) (u' : ℕ → V), Odd L' → WalkFn G L' u' → u' 0 = x → u' L' = y → L ≤ L'

/-- A fold walk: a walk of length `L` whose only repeated vertices sit at mirror positions about the
fold edge `u c u (c+1)`. -/
structure FoldWalk (G : SimpleGraph V) (u : ℕ → V) (L c : ℕ) : Prop where
  walk : WalkFn G L u
  sym : ∀ p q, p < q → q ≤ L → u p = u q → p + q = 2 * c + 1

end Cycbp


