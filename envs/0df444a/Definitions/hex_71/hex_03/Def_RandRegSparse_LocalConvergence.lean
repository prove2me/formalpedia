-- Prove2me | Definitions.hex_71.hex_03.Def_RandRegSparse_LocalConvergence
-- name    : RandRegSparse_LocalConvergence
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:33:19.465949+00:00
-- url     : https://prove2.me/theorems/71030367-1e95-5491-98b3-64b4b078194c
-- title:
--   Rooted balls, empirical neighbourhood frequencies and the unimodular Galton–Watson tree
-- statement:
--   1. **Ball** $B^G_r(u)$: the subgraph induced by the vertices at graph distance at most $r$ from $u$, rooted at $u$. **Rooted isomorphism** with a finite rooted graph $(H,h)$ is a graph isomorphism of the ball onto $H$ sending $u$ to $h$.
--   2. **Empirical frequency** (Lemma B.6): $p_G(H^\star)=\frac1{|V(G)|}\sum_{u}\mathbf 1\{B^G_r(u)\cong H^\star\}$.
--   3. **Unimodular Galton–Watson tree** (Definition B.7): the root has offspring law $\pi$ and every other vertex has the size-biased law $\hat\pi_k=(k+1)\pi_{k+1}/\sum_kk\pi_k$ (B.2). $\nu(B_r(o)\cong H^\star)$ is the probability that its depth-$r$ ball is rooted-isomorphic to $H^\star$.
--
--   **Formalization Note** A realization of the tree, truncated at depth $r$, is an ordered (Ulam–Harris) tree. The probability of a given ordered tree is the product, over vertices at depth $<r$, of the probability of that vertex's number of children. $\nu(B_r(o)\cong H^\star)$ sums this over the ordered trees whose graph is rooted-isomorphic to $H^\star$; the sum has finitely many nonzero terms for a finitely supported $\pi$. Test graphs $H^\star$ are finite graphs on $\mathrm{Fin}\,m$; balls are finite, so infinite $H^\star$ contribute $0$ on both sides. The frequency is $0$ on an empty vertex set.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Section B.3 and Definition B.7, pp. 44–45

import Mathlib

/-!
# Rooted balls, empirical neighbourhood frequencies and the unimodular Galton–Watson tree

Li, Niu, Wei and Xu, *Optimality of Random Regular Graphs in Sparse Network Designs*,
arXiv:2606.14995v2, Section B.3, pp. 44–45: rooted graphs and rooted isomorphism, the radius-`r`
neighbourhood `B_r^G(o)`, the empirical frequency `p_{G_n}(H⋆)` of Lemma B.6, and
Definition B.7 (unimodular Galton–Watson tree).

**Formalization Note.**
* `ballSet G u r`: the vertices joined to `u` by a walk of length at most `r` (graph distance at
  most `r`; unreachable vertices are excluded). `B_r^G(u)` is the induced graph on it, rooted at `u`.
* `BallIso G u r H h`: `B_r^G(u)` is rooted-isomorphic to the finite rooted graph `(H, h)`,
  `H : SimpleGraph (Fin m)`. Every finite rooted graph is isomorphic to one on some `Fin m`; balls
  of finite graphs and of the (locally finite) UGW tree are finite, so for an infinite `H⋆` both
  sides of the criterion of Lemma B.6 are `0` and finite `H` loses nothing.
* `ballFrac G r H h = p_G(H⋆) = (1/|V(G)|) ∑_u 1{B_r^G(u) ≅ H⋆}` for a graph on a finite vertex
  type; on the empty vertex type it is `0` (`1/0 = 0` in Lean).
* The UGW tree (Definition B.7): the root has offspring law `π`, every other vertex the size-biased
  law `π̂_k = (k+1)π_{k+1} / ∑_k kπ_k` (B.2) (`sizeBiased`). A realization truncated at depth `r` is
  an ordered (Ulam–Harris) tree `PTree`; `ballProb π π̂ r true T` is the probability that the
  depth-`r` truncation of the branching process is the ordered tree `T` (product over the vertices
  at depth `< r` of the probability of their number of children; vertices at depth `r` are shown
  without children, and a `T` deeper than `r` has probability `0`). Its vertices are the addresses
  `a : List ℕ` (child indices from the root, `PTree.HasAddr`), adjacent when one extends the other
  by one index; the root is `[]`. `ugwBallProb π r H h = ν(B_r(o) ≅ (H, h))` sums `ballProb` over
  the ordered trees rooted-isomorphic to `(H, h)`. The sum is a `tsum` of nonnegative terms; for an
  offspring law with finite support (the binomial law of Lemma 4.9) only finitely many trees have
  positive probability, so it is a finite sum.
-/

namespace RandRegSparse

/-- The vertices at graph distance at most `r` from `u`. -/
def ballSet {V : Type*} (G : SimpleGraph V) (u : V) (r : ℕ) : Set V :=
  {v | ∃ w : G.Walk u v, w.length ≤ r}

lemma mem_ballSet_self {V : Type*} (G : SimpleGraph V) (u : V) (r : ℕ) : u ∈ ballSet G u r :=
  ⟨SimpleGraph.Walk.nil, Nat.zero_le r⟩

/-- The rooted ball `B_r^G(u)` is rooted-isomorphic to `(H, h)`. -/
def BallIso {V : Type*} (G : SimpleGraph V) (u : V) (r : ℕ) {m : ℕ}
    (H : SimpleGraph (Fin m)) (h : Fin m) : Prop :=
  ∃ e : G.induce (ballSet G u r) ≃g H, e ⟨u, mem_ballSet_self G u r⟩ = h

open scoped Classical in
/-- The empirical frequency `p_G(H⋆)` of vertices whose radius-`r` ball is rooted-isomorphic to
`(H, h)`. -/
noncomputable def ballFrac {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) {m : ℕ}
    (H : SimpleGraph (Fin m)) (h : Fin m) : ℝ :=
  ((Finset.univ.filter (fun u => BallIso G u r H h)).card : ℝ) / (Fintype.card V : ℝ)

/-- Ordered rooted trees (each vertex has an ordered list of children). -/
inductive PTree : Type
  | node : List PTree → PTree

/-- The children of the root. -/
def PTree.children : PTree → List PTree
  | .node cs => cs

/-- `a` is the address of a vertex of `T` (the list of child indices from the root). -/
def PTree.HasAddr : PTree → List ℕ → Prop
  | _, [] => True
  | .node cs, i :: a => ∃ hi : i < cs.length, (cs.get ⟨i, hi⟩).HasAddr a

/-- The graph of an ordered tree on its vertex addresses. -/
def PTree.graph (T : PTree) : SimpleGraph {a : List ℕ // T.HasAddr a} :=
  SimpleGraph.fromRel (fun a b => ∃ i : ℕ, b.1 = a.1 ++ [i])

/-- The root `[]` of an ordered tree. -/
def PTree.root (T : PTree) : {a : List ℕ // T.HasAddr a} :=
  ⟨[], by cases T; simp [PTree.HasAddr]⟩

/-- Probability that the depth-`r` truncation of the branching process with root offspring law
`π` (if `isRoot`) or `πh` (otherwise) is the ordered tree `T`. -/
noncomputable def ballProb (π πh : ℕ → ℝ) : ℕ → Bool → PTree → ℝ
  | 0, _, T => if T.children = [] then 1 else 0
  | r + 1, isRoot, T =>
      (if isRoot then π else πh) T.children.length *
        (T.children.map (fun c => ballProb π πh r false c)).prod

/-- The size-biased offspring law `π̂_k = (k+1)π_{k+1} / ∑_k kπ_k` (B.2). -/
noncomputable def sizeBiased (π : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * π (k + 1) / ∑' j : ℕ, (j : ℝ) * π j

open scoped Classical in
/-- `ν(B_r(o) ≅ (H, h))` for the unimodular Galton–Watson tree with root offspring law `π`. -/
noncomputable def ugwBallProb (π : ℕ → ℝ) (r : ℕ) {m : ℕ} (H : SimpleGraph (Fin m))
    (h : Fin m) : ℝ :=
  ∑' T : PTree,
    if (∃ e : T.graph ≃g H, e T.root = h) then ballProb π (sizeBiased π) r true T else 0

end RandRegSparse


