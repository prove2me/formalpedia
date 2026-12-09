-- Prove2me | Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd
-- name    : FMS1_Even_Lower_StepOdd
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:27:04.50752+00:00
-- url     : https://prove2.me/theorems/f97e3141-9c7d-59c2-ae79-d09ea809be47
-- title:
--   A weak per-step bound $W(B)$ derived from the edge invariant on $P^{\Delta}$
-- statement:
--   This bundle defines an auxiliary predicate used in the inductive step of the edge invariant on $P^{\Delta}$ when the new edge joins indices of different parity.
--
--   For an integer $B$ and natural numbers $x,y$ (vertex indices), `StepOdd.W B x y` holds iff:
--
--   1. if $x+y$ is odd, then $x-y\le B$ and $y-x\le B$, i.e. $|x-y|\le B$;
--   2. if $x+y$ is even, then $x+1\le B$ and $y+1\le B$, i.e. $x,y\le B-1$.
--
--   The comparisons are in $\mathbb Z$. In words: an odd step moves the index by at most $B$, and an even step has both ends at most $B-1$.
--
--   According to the module docstring, `W` is a weak consequence of `LInv` for each consecutive pair of a sequence of $k$ indices; the module proves that if consecutive pairs satisfy `LInv k i` ($i\ge2$) and the ends have different parity, then the ends satisfy `LInv k (i+1)`. This is the odd-target inductive step for the even-$k$ lower bound.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_79.hex_cc.Def_FMS1_Even_Lower_Inv
import Mathlib.Tactic.LinearCombination

/-!
# Support `evl.step_odd`: the odd-target step of the invariant for `i ≥ 2`

A sequence of `k` indices whose consecutive pairs satisfy `LInv k i` (`i ≥ 2`) and whose ends
have different parity: the ends satisfy `LInv k (i+1)` (inductive step of main.tex Lemma 5.3, in
the symmetric form `±(a − c) ∈ A_{i+1}`).
-/

namespace Cycbp

namespace StepOdd

/-- Weak per-step consequence of `LInv`: an odd step moves by at most `B`, an even step has both
ends `≤ B − 1`. -/
def W (B : ℤ) (x y : ℕ) : Prop :=
  ((x + y) % 2 = 1 → (x : ℤ) - y ≤ B ∧ (y : ℤ) - x ≤ B) ∧
  ((x + y) % 2 = 0 → (x : ℤ) + 1 ≤ B ∧ (y : ℤ) + 1 ≤ B)

end StepOdd

end Cycbp


