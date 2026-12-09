-- Prove2me | Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
-- name    : FMS1_StepBridge
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:26:14.372723+00:00
-- url     : https://prove2.me/theorems/2b109a8f-afd3-5dae-a91a-0e1ba1eeeaa7
-- title:
--   Adjacency of the $k$-cycle on natural-number indices (bridge from copy counting to the path-based step)
-- statement:
--   This bundle provides an index description of the $k$-cycle, used to identify the copy-counting step of the $C_k$-process with the path-based step `Cycbp.step`.
--
--   For natural numbers $k,i,j$, `CAdj k i j` holds iff $i$ and $j$ are adjacent in the cycle $0,1,\dots,k-1,0$ written on natural-number indices:
--   $$i+1=j\quad\text{or}\quad j+1=i\quad\text{or}\quad\{i,j\}=\{0,\,k-1\},$$
--   where the last alternative is stated as ($i=0$ and $j+1=k$) or ($j=0$ and $i+1=k$). No range condition $i,j<k$ is built in.
--
--   The bundle otherwise only opens the namespace `FMS1.StepBridge` and declares variable types (a finite vertex type $V$ and a type $W$).
--
--   According to the module header, this supports the statement that, for $k\ge3$ and a graph $G$ on a finite vertex type, the one-step operator of the $C_k$-process that adds every pair whose addition increases the number of copies of $C_k$ coincides with `Cycbp.step k`, which adds $xy$ ($x\ne y$) iff $G$ has a simple path on $k$ vertices from $x$ to $y$. This is how the Lean proof of Theorem 1.2 connects the process defined by copy counting with the path-based language.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_b3.hex_b2.Def_FMS1_HProcess
import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Support `sup.step_bridge`: the copy-counting `C_k` step equals the path-based step

For `k ≥ 3` and a graph `G` on a finite vertex type, the paper's one-step operator of the
`C_k`-process (adding every pair whose addition increases the number of copies of `C_k`) is the
path-based step `Cycbp.step k`: add `xy` (`x ≠ y`) iff `G` has a simple path on `k` vertices from
`x` to `y`.
-/

namespace FMS1

open SimpleGraph

namespace StepBridge

/-- Adjacency in the `k`-cycle, on natural-number indices. -/
def CAdj (k i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k)

variable {V : Type*}

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

end FMS1


