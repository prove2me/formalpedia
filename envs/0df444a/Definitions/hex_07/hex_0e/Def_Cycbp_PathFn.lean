-- Prove2me | Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
-- name    : Cycbp_PathFn
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:23:57.215934+00:00
-- url     : https://prove2.me/theorems/070e802e-ac3d-5a40-ad00-95f98b5fe2be
-- title:
--   Simple paths on $k$ vertices as index functions $f:\mathbb N\to V$
-- statement:
--   This bundle provides an index-based description of simple paths, in which a path is a function from the natural numbers to the vertex set.
--
--   For a simple graph $G$ on $V$, a natural number $k$, a function $f:\mathbb N\to V$ and vertices $x,y$, the structure `IsPathFn G k f x y` states that $f(0),f(1),\dots,f(k-1)$ is a simple path in $G$ from $x$ to $y$ on $k$ vertices. Its fields are:
--
--   1. `pos`: $k>0$;
--   2. `start`, `stop`: $f(0)=x$ and $f(k-1)=y$;
--   3. `adj`: $f(i)\sim_G f(i+1)$ for every $i$ with $i+1<k$;
--   4. `inj`: $f$ is injective on $\{0,\dots,k-1\}$, i.e. $f(i)=f(j)$ with $i,j<k$ implies $i=j$.
--
--   Values of $f$ at indices $\ge k$ are irrelevant. The definition is designed as an index form of `HasKPath G k x y` (a path from $x$ to $y$ on exactly $k$ vertices), in which all index arithmetic stays in $\mathbb N$.
--
--   Path functions are the common format for paths in the later bundles (extraction, cycles with pendant vertices, far pairs, the even-case walks).
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- `f 0, …, f (k-1)` is a simple path in `G` from `x` to `y` (on `k ≥ 1` vertices). -/
structure IsPathFn (G : SimpleGraph V) (k : ℕ) (f : ℕ → V) (x y : V) : Prop where
  pos : 0 < k
  start : f 0 = x
  stop : f (k - 1) = y
  adj : ∀ i, i + 1 < k → G.Adj (f i) (f (i + 1))
  inj : ∀ i j, i < k → j < k → f i = f j → i = j

end Cycbp


