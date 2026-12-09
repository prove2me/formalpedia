-- Prove2me | Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
-- name    : Cycbp_PathRound
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:25:51.755939+00:00
-- url     : https://prove2.me/theorems/e0f0ce07-dfef-5578-a706-7bd23b057dd1
-- title:
--   The process on the path $P_n$ and the round-two difference set $S_2$
-- statement:
--   This bundle defines the $C_k$-process started at a path and the set of differences realised in its second round.
--
--   **The rounds on a path.** For $k,n,i\in\mathbb N$, `PP k n i` $=P_n^i$ is the graph after $i$ rounds of the $C_k$-process (`proc`) started at Mathlib's path graph `pathGraph n`, which has vertex set `Fin n` $=\{0,\dots,n-1\}$ and edges $\{j,j+1\}$.
--
--   **The set $S_2$.** Write $b=k-1$. For natural numbers $k,e$, `S2 k e` holds iff there are $s,p,q\in\mathbb N$ with
--   $$p+q+s=k-1,\qquad e+q=s(k-1)+p,\qquad e\ge 1 .$$
--   Equivalently $e=s\,b+t$ with $0\le s\le b$, $t=p-q$, $|t|\le b-s$, $t\equiv b-s\pmod 2$, and $e\ge1$; when $k$ is odd ($b$ even) the parity condition reads $t\equiv s\pmod 2$, as in the docstring. Everything is phrased with natural numbers so that no subtraction occurs.
--
--   According to the module header and the uses of `S2`, these definitions serve the round-by-round description of $P_n^i$ (round 1, signed differences, round 2) leading to the running time of paths for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

/-- `P_n^i`. -/
abbrev PP (k n i : ℕ) : SimpleGraph (Fin n) := proc k (pathGraph n) i

/-! ## Round 1 -/

/-! ## The signed-difference obstruction -/

/-! ## Reflection `v ↦ n − 1 − v` -/

/-! ## Round 2 -/

/-- `e ∈ S_2`: `e = s·b + t` with `0 ≤ s ≤ b`, `t ≡ s (mod 2)`, `|t| ≤ b − s`, `e ≥ 1` (b = k − 1),
written with `t = p − q`, `p + q = b − s` (so every quantity is a natural number). -/
def S2 (k e : ℕ) : Prop :=
  ∃ s p q : ℕ, p + q + s = k - 1 ∧ e + q = s * (k - 1) + p ∧ 1 ≤ e

/-! ## Facts about `S_2` -/

/-! ## Building blocks -/

/-! ## Corollary "running time of paths" -/

end Cycbp


