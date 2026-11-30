-- Prove2me | Definitions.hex_6c.hex_ae.Def_FoundationsML_MultiClass_CostTree
-- name    : FoundationsML_MultiClass_CostTree
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:26:42.767056+00:00
-- url     : https://prove2.me/theorems/6cae53ee-2e74-4e8f-ba8f-01b2451db1f3
-- title:
--   Cost-annotated decision trees, prunings, and the objective $G_\lambda$ (9.15)
-- statement:
--   Definitions for the grow-then-prune method for decision trees (Section 9.3.3).
--
--   1. **`CostTree`**: a binary tree in which every node $n$, internal or leaf, carries the real number $|n|F(n)$. This is the total impurity the node would incur if it were a leaf, for example the number of training points at $n$ that are misclassified by the majority label.
--   2. **`numLeaves`**: the number of leaves $|\widetilde{\mathrm{tree}}|$.
--   3. **`leafCost`**: the total empirical impurity $\widehat R(\mathrm{tree})=\sum_{n\in\widetilde{\mathrm{tree}}}|n|F(n)$, summed over the leaves.
--   4. **`IsPruning T' T`**: $T'$ is obtained from $T$ by collapsing some internal nodes into leaves, i.e. by replacing the sub-tree rooted at a node $n'$ with a leaf carrying the cost $|n'|F(n')$.
--   5. **`objective`**: the regularized objective (9.15),
--   $$
--   G_\lambda(\mathrm{tree})=\sum_{n\in\widetilde{\mathrm{tree}}}|n|F(n)+\lambda\,|\widetilde{\mathrm{tree}}| .
--   $$
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3, grow-then-prune strategy and objective (9.15), pp. 227-228

import Mathlib

namespace FoundationsML.MultiClass

/-- A binary decision tree annotated, at every node `n`, with the real number `c = |n| F(n)`:
the total impurity (e.g. number of misclassified training points) that node `n` would incur if it
were a leaf (Mohri–Rostamizadeh–Talwalkar, Foundations of Machine Learning, 2nd ed., §9.3.3). -/
inductive CostTree : Type
  | leaf (c : ℝ) : CostTree
  | node (c : ℝ) (l r : CostTree) : CostTree

namespace CostTree

/-- Number of leaves `|~tree|`. -/
def numLeaves : CostTree → ℕ
  | leaf _ => 1
  | node _ l r => numLeaves l + numLeaves r

/-- Total empirical impurity `R̂(tree) = ∑_{n ∈ ~tree} |n| F(n)` over the leaves. -/
def leafCost : CostTree → ℝ
  | leaf c => c
  | node _ l r => leafCost l + leafCost r

/-- `IsPruning T' T`: `T'` is a sub-tree of `T` obtained by collapsing some internal nodes of `T`
into leaves (replacing the sub-tree rooted at a node by a leaf carrying that node's cost). -/
inductive IsPruning : CostTree → CostTree → Prop
  | leaf (c : ℝ) : IsPruning (leaf c) (leaf c)
  | collapse (c : ℝ) (l r : CostTree) : IsPruning (leaf c) (node c l r)
  | node (c : ℝ) {l l' r r' : CostTree} :
      IsPruning l' l → IsPruning r' r → IsPruning (node c l' r') (node c l r)

/-- The grow-then-prune objective (9.15): `G_λ(tree) = ∑_{n ∈ ~tree} |n| F(n) + λ |~tree|`. -/
noncomputable def objective (lam : ℝ) (T : CostTree) : ℝ :=
  leafCost T + lam * (numLeaves T : ℝ)

end CostTree

end FoundationsML.MultiClass


