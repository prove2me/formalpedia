-- Prove2me | Definitions.hex_07.hex_fc.Def_ExpAssortNest_DLevelModel
-- name    : ExpAssortNest_DLevelModel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:30.025386+00:00
-- url     : https://prove2.me/theorems/07fca91c-1e8a-5d81-b015-1deba617bea2
-- title:
--   Appendix C — the d-level Nested Logit model on a rooted tree
-- statement:
--   Items are the leaves of a finite rooted tree whose internal nodes are nests; item weights $v_i>0$ and $\lambda_N\in(0,1]$. For an assortment $S$: $v_i(S)=v_i\mathbf 1(i\in S)$, $v_N(S)=(\sum_{K\in\mathrm{Ch}(N)}v_K(S))^{\lambda_N}$, $P(K\mid N,S)=v_K(S)/\sum_{L\in\mathrm{Ch}(N)}v_L(S)$, and $\phi(i,S)$ is the product of these conditional probabilities along the root-to-leaf path of $i$. $P(N\mid S)=\sum_{i\in\mathrm{Leaf}(N)}\phi(i,S)$, $N_{\mathrm{par}}(i)$ is the parent of item $i$, $\mathrm{BF}(i,S)=\phi(i,S)/\phi(i,[n])$.
--
--   **Formalization Note** Internal nodes are `Fin m`, with parent maps `parItem` and `parNode` (`none` exactly at the root), an acyclicity witness and a child for every node: any finite rooted tree with items as leaves at any depth (the paper's depth-$d$ trees are a special case). No outside option, as printed. `sibItems i` is $N_{\mathrm{par}}(i)$ as a set of items (the item children of $i$'s parent); `IsItemLevel N`: $N$ has item children and no internal-node child. `nodeWeight` and `reach` use recursion of depth $m$, which suffices in an acyclic tree.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Appendix C, pp. 41–43

import Mathlib

namespace ExpAssortNest

/-!
# The d-level Nested Logit model (Appendix C)

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Appendix C, pp. 41–42 (and Section C.1, p. 43).

Items are the leaves of a rooted tree whose internal nodes are nests. Each item has a weight
`v_i > 0`, each internal node `N` a dissimilarity parameter `λ_N ∈ (0, 1]`.
`v_i(S) = v_i · 1(i ∈ S)`; for an internal node `v_N(S) = (∑_{K ∈ Ch(N)} v_K(S))^{λ_N}`;
`P(K | N, S) = v_K(S) / ∑_{L ∈ Ch(N)} v_L(S)` for a child `K` of `N`; `φ(i, S)` is the product of
`P(a_{h+1}(i) | a_h(i), S)` along the root-to-leaf path of `i`; `P(N | S) = ∑_{i ∈ Leaf(N)} φ(i, S)`
(p. 42); `N_par(i)` is the parent of item `i` (p. 43); `BF(i, S) = φ(i, S)/φ(i, [n])`.

**Formalization Note.**
* Internal nodes are `Fin m`; `parItem i` is the parent node of item `i`, `parNode N` the
  parent of node `N` (`none` exactly at the root). Acyclicity is a height function that
  strictly increases from child to parent; every internal node has a child. This is any finite
  rooted tree with items as leaves (leaves at any depth, a node may have both item and node
  children); the paper's trees of depth `d` are the case where every leaf is at depth `d`.
* The printed model has no outside option (p. 42), as here.
* `leaves N` is `Leaf(N)`; for a nest `N` and an assortment `S`, the paper's `N ∩ S` is
  `leaves N ∩ S`.
* `nodeWeight S N = v_N(S)` and `reach S N` (the product of the conditional probabilities along
  the path from the root to `N`) are defined by recursion of depth `m`, which exceeds every
  chain of internal nodes in an acyclic tree; the depth-`0` values are never reached.
* `phi i S = φ(i, S)`, which is `0` for `i ∉ S` (its factor `v_i(S) = 0`); `nestProb S N` is
  `P(N | S)`; `bf i S = BF(i, S)`.
* `sibItems i = {j : N_par(j) = N_par(i)}`, the items that are children of `i`'s parent:
  the paper's `N_par(i)` "as a set of items" (`j ∈ N_par(i)`, `|N_par(i)|`).
* `IsItemLevel N`: `N` has an item child and no internal-node child (an item-level nest, whose
  weight is eq. (17) of p. 45).
-/

/-- A finite rooted nesting tree with items `Fin n` as leaves and internal nodes `Fin m`,
with the Nested Logit parameters (Appendix C, p. 41). -/
structure DLevelNL (n m : ℕ) where
  /-- The root node. -/
  root : Fin m
  /-- The parent (internal) node of each item. -/
  parItem : Fin n → Fin m
  /-- The parent of each internal node; `none` exactly at the root. -/
  parNode : Fin m → Option (Fin m)
  root_iff : ∀ N, parNode N = none ↔ N = root
  acyclic : ∃ h : Fin m → ℕ, ∀ N N', parNode N = some N' → h N < h N'
  has_child : ∀ N, (∃ i, parItem i = N) ∨ (∃ K, parNode K = some N)
  /-- Item weights `v_i > 0`. -/
  v : Fin n → ℝ
  v_pos : ∀ i, 0 < v i
  /-- Dissimilarity parameters `λ_N ∈ (0, 1]`. -/
  lam : Fin m → ℝ
  lam_pos : ∀ N, 0 < lam N
  lam_le_one : ∀ N, lam N ≤ 1

namespace DLevelNL

variable {n m : ℕ} (T : DLevelNL n m)

/-- The `k`-th ancestor of an internal node (`0`-th: itself). -/
def nodeAnc : ℕ → Fin m → Option (Fin m)
  | 0, N => some N
  | k + 1, N => (nodeAnc k N).bind T.parNode

/-- `Leaf(N)`: the items in the subtree rooted at the internal node `N`. -/
def leaves (N : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ k ∈ Finset.range m, T.nodeAnc k (T.parItem i) = some N)

/-- `N_par(i)` as a set of items: the item children of the parent of `i`. -/
def sibItems (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => T.parItem j = T.parItem i)

/-- An item-level nest: a node with at least one item child and no internal-node child. -/
def IsItemLevel (N : Fin m) : Prop :=
  (∃ i, T.parItem i = N) ∧ ∀ K, T.parNode K ≠ some N

/-- The induced weight of a leaf, `v_i(S) = v_i · 1(i ∈ S)`. -/
noncomputable def itemWeight (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then T.v i else 0

/-- Recursion for `v_N(S)` with a depth budget. -/
noncomputable def nodeWeightAux (S : Finset (Fin n)) : ℕ → Fin m → ℝ
  | 0, _ => 0
  | h + 1, N =>
      ((∑ i ∈ Finset.univ.filter (fun i => T.parItem i = N), T.itemWeight S i) +
        ∑ K ∈ Finset.univ.filter (fun K => T.parNode K = some N), nodeWeightAux S h K) ^ T.lam N

/-- The induced weight `v_N(S) = (∑_{K ∈ Ch(N)} v_K(S))^{λ_N}` of an internal node. -/
noncomputable def nodeWeight (S : Finset (Fin n)) (N : Fin m) : ℝ := T.nodeWeightAux S m N

/-- `∑_{K ∈ Ch(N)} v_K(S)`, the total induced weight of the children of `N`. -/
noncomputable def childSum (S : Finset (Fin n)) (N : Fin m) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => T.parItem i = N), T.itemWeight S i) +
    ∑ K ∈ Finset.univ.filter (fun K => T.parNode K = some N), T.nodeWeight S K

/-- Recursion for the probability of reaching node `N` from the root, with a depth budget. -/
noncomputable def reachAux (S : Finset (Fin n)) : ℕ → Fin m → ℝ
  | 0, _ => 1
  | k + 1, N =>
      match T.parNode N with
      | none => 1
      | some N' => reachAux S k N' * (T.nodeWeight S N / T.childSum S N')

/-- The product of `P(a_{h+1} | a_h, S)` along the path from the root to the node `N`. -/
noncomputable def reach (S : Finset (Fin n)) (N : Fin m) : ℝ := T.reachAux S m N

/-- The choice probability `φ(i, S)`: the product of the conditional probabilities along the
root-to-leaf path of `i` (p. 42). -/
noncomputable def phi (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  T.reach S (T.parItem i) * (T.itemWeight S i / T.childSum S (T.parItem i))

/-- The nest share `P(N | S) = ∑_{i ∈ Leaf(N)} φ(i, S)` (p. 42). -/
noncomputable def nestProb (S : Finset (Fin n)) (N : Fin m) : ℝ :=
  ∑ i ∈ T.leaves N, T.phi i S

/-- The boost factor `BF(i, S) = φ(i, S) / φ(i, [n])`. -/
noncomputable def bf (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  T.phi i S / T.phi i Finset.univ

end DLevelNL

end ExpAssortNest


