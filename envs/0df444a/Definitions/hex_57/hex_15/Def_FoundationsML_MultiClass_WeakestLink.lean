-- Prove2me | Definitions.hex_57.hex_15.Def_FoundationsML_MultiClass_WeakestLink
-- name    : FoundationsML_MultiClass_WeakestLink
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:51.492826+00:00
-- url     : https://prove2.me/theorems/5715756a-d933-46e1-8b1f-15b0ae7d6a13
-- title:
--   Weakest-link pruning sequence $\mathrm{tree}^{(0)},\dots,\mathrm{tree}^{(n)}$
-- statement:
--   Definitions for the weakest-link pruning sequence of the grow-then-prune method (Section 9.3.3). They are built on the cost-annotated trees `CostTree`, in which every node $n$ carries $|n|F(n)$.
--
--   1. **`link c l r`**: for an internal node $n'$ with sub-tree $\mathrm{tree}'=$ `node c l r`, the per-node increase in empirical impurity caused by collapsing $n'$,
--   $$
--   r(\mathrm{tree},n')=\frac{|n'|F(n')-\widehat R(\mathrm{tree}')}{|\widetilde{\mathrm{tree}'}|-1}.
--   $$
--   2. **`linkMin T`**: the smallest value of $r(\mathrm{tree},n')$ over all internal nodes $n'$ of $T$, or `none` when $T$ is a single leaf. The helper `omin` is the minimum on optional reals.
--   3. **`pruneAt θ T`**: collapse, top-down, every internal node $n'$ with $r(T,n')\le\theta$ into a leaf carrying $|n'|F(n')$.
--   4. **`pruneStep T`**: one step of the pruning procedure, which collapses all internal nodes attaining the smallest increase, i.e. `pruneAt (linkMin T) T`. A single leaf is left unchanged.
--   5. **`pruneSeq T i`**: the nested sequence $\mathrm{tree}^{(0)}=T$, $\mathrm{tree}^{(i+1)}=$ `pruneStep` $\mathrm{tree}^{(i)}$.
--
--   The values $r$ are computed in the current tree $\mathrm{tree}^{(i)}$. When several nodes attain the smallest increase, all of them are pruned simultaneously, as in the book.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3, pruning sequence and the increase r(tree(i), n'), pp. 227-228

import Mathlib
import Definitions.hex_6c.hex_ae.Def_FoundationsML_MultiClass_CostTree

namespace FoundationsML.MultiClass

namespace CostTree

/-- Minimum of two optional reals (`none` plays the role of `+∞`). -/
def omin : Option ℝ → Option ℝ → Option ℝ
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)

/-- The per-node increase `r(tree, n') = (|n'| F(n') - R̂(tree')) / (|~tree'| - 1)` caused by
collapsing the internal node `n' = node c l r` (whose sub-tree is `tree' = node c l r`). -/
noncomputable def link (c : ℝ) (l r : CostTree) : ℝ :=
  (c - leafCost (node c l r)) / ((numLeaves (node c l r) : ℝ) - 1)

/-- Smallest value of `r(tree, n')` over the internal nodes `n'` of a tree (`none` for a leaf). -/
noncomputable def linkMin : CostTree → Option ℝ
  | leaf _ => none
  | node c l r => omin (some (link c l r)) (omin (linkMin l) (linkMin r))

/-- Collapse (top-down) every internal node whose increase `r` is at most `θ`. -/
noncomputable def pruneAt (θ : ℝ) : CostTree → CostTree
  | leaf c => leaf c
  | node c l r => if link c l r ≤ θ then leaf c else node c (pruneAt θ l) (pruneAt θ r)

/-- One step of the weakest-link pruning: collapse all internal nodes attaining the smallest
increase `r` (a leaf is left unchanged). -/
noncomputable def pruneStep (T : CostTree) : CostTree :=
  match linkMin T with
  | none => T
  | some a => pruneAt a T

/-- The weakest-link pruning sequence `tree(0) = tree`, `tree(i+1) = pruneStep tree(i)`. -/
noncomputable def pruneSeq (T : CostTree) : ℕ → CostTree
  | 0 => T
  | i + 1 => pruneStep (pruneSeq T i)

end CostTree

end FoundationsML.MultiClass


