-- Prove2me | Definitions.hex_01.hex_09.Def_Cycbp_Extract
-- name    : Cycbp_Extract
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:25:07.214709+00:00
-- url     : https://prove2.me/theorems/0109dbb3-50e0-56d0-b752-cc406960823d
-- title:
--   Output of the extraction step: a vertex set $M$ with $|M|\le 2k-3$ containing a $k$-path $W$ and a pair $x,y$
-- statement:
--   This bundle defines the data produced by the extraction step in the analysis of close pairs, together with the vertex set of a path function.
--
--   **Extracted data.** Let $G$ be a simple graph on $V$ (with decidable equality), $k\in\mathbb N$, $x,y\in V$, $M$ a finite set of vertices and $W:\mathbb N\to V$. Then `Extracted G k x y M W` holds when:
--
--   1. $W$ is a simple path on $k$ vertices in $G$ between some two vertices $w_0,w_1$ (`IsPathFn G k W w0 w1`);
--   2. $W(t)\in M$ for every $t<k$;
--   3. $x\in M$ and $y\in M$;
--   4. $|M|+3\le 2k$, that is $|M|\le 2k-3$;
--   5. every $z\in M$ is joined to some path vertex $W(t)$, $t<k$, by a walk of $G$ all of whose vertices lie in $M$.
--
--   Condition 5 replaces the statement that $M$ spans a tree containing $W$: it is what is used about $M$, namely that every vertex of $M$ reaches the path inside $M$.
--
--   **Vertex set of a path function.** `pset n f` is the finite set $\{f(0),f(1),\dots,f(n-1)\}$, the image of $\{0,\dots,n-1\}$ under $f$.
--
--   According to the module header, this is the output of the extraction lemma, which is used in the theorem on close pairs (distances to a cycle, and the case $k=5$).
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- The output of the extraction: a `k`-path `W` inside `M`, `x, y ∈ M`, `|M| ≤ 2k-3`, and every
vertex of `M` is joined to `W` by a walk inside `M`. -/
def Extracted (G : SimpleGraph V) (k : ℕ) (x y : V) (M : Finset V) (W : ℕ → V) : Prop :=
  (∃ w0 w1, IsPathFn G k W w0 w1) ∧ (∀ t, t < k → W t ∈ M) ∧ x ∈ M ∧ y ∈ M ∧ M.card + 3 ≤ 2 * k ∧
  ∀ z ∈ M, ∃ t, t < k ∧ ∃ w : G.Walk z (W t), ∀ v ∈ w.support, v ∈ M

/-- The vertex set of a path function. -/
def pset (n : ℕ) (f : ℕ → V) : Finset V := (Finset.range n).image f

end Cycbp


