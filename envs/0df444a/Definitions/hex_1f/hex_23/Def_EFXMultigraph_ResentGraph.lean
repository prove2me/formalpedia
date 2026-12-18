-- Prove2me | Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
-- name    : EFXMultigraph_ResentGraph
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:09.017247+00:00
-- url     : https://prove2.me/theorems/1f2378d4-dc19-5468-88aa-1b567187ba2e
-- title:
--   Definitions 2.4–2.13, 3.1, 4.1 and Algorithms 1–4 — unitary, basic, simple and height-one allocations, resent graph, critical paths and tree reduction
-- statement:
--   Fix unit bundles. $X$ is **unitary for $i$** (Def. 2.4) if $X_i\cap E_{i,j}\in\{a_{i,j},b_{j,i},\emptyset\}$ for every $j\ne i$ and $v_i(X_i)\ge v_i(B)$ for every unallocated unit bundle $B$ (no good of $B$ allocated). Agent $u$ **resents** $v$ ($u\to v$) if $a_{u,v}\succ_uX_u$; $u$ **most-resents** $v$ if moreover $a_{u,v}\succeq_ua_{u,j}$ for all $j$ (Def. 2.6). The **resent graph** has an arc $u\to v$ whenever $u$ resents $v$ (Def. 2.9). $X$ is **basic** (Def. 2.10) if it is an orientation, unitary, its resent graph is a forest, and $i\to j$ implies $X_j=a_{j,i}$; **height-one** if basic with no directed path of length two; **simple** if basic and each agent holds at most one unit bundle.
--
--   **Sets (Def. 3.1).** $R(X)$: resented agents; $R_i(X)$: agents resented by $i$; $A_i(X)=\bigcup_{j:X_i\cap E_{i,j}=X_j\cap E_{i,j}=\emptyset}a_{i,j}\cup\bigcup_{j:X_i\cap E_{i,j}=\emptyset\ne X_j\cap E_{i,j}}(E_{i,j}\setminus X_j)$; $B_i=\bigcup_{j\ne i}b_{j,i}$; $C_i(X)=\bigcup_{j\in R(X)}a_{i,j}$; $D_i(X)=\bigcup_{j\in R(X)}b_{j,i}$.
--
--   **Choose and Algorithm 1.** $Choose(i)$ returns a most valuable (for $i$) unallocated unit bundle that $i$ may hold; Greedy Orientation lets agents $1,\dots,n$ pick $X_i\leftarrow Choose(i)$ in order.
--
--   **Critical path (Def. 4.1) and Algorithms 2–4.** For a resent tree with root $r$ and height $\ge2$, the critical path starts at $r$, continues to a non-leaf child $i$ of $r$ maximizing $v_r(a_{r,i})$, then always to a child most-resented by the current vertex, and ends at a leaf. **BreakTree** gives each path agent $i_\ell$ ($\ell<k$) the bundle $a_{i_\ell,i_{\ell+1}}$ and $i_k$ a value of $Choose(i_k)$. **Reduce Trees**$(X,i)$ repeats BreakTree on the tree rooted at the last end vertex while its height exceeds one. **Remove Trees** (Algorithm 4) runs Reduce Trees on the root of any tree of height more than one until none is left.
--
--   **Formalization Note.** A forest has no undirected cycle and no pair of mutual resentments. "Holds exactly one unit bundle" means $X_i=a_{i,j}$ or $X_i=b_{j,i}$ for some $j\ne i$. Choose ranges over the bundles $a_{i,j},b_{j,i}$ agent $i$ may hold (Def. 2.4; the proof of Lemma 2.14 uses exactly these), and returns $\emptyset$ when none is unallocated (only possible for $n=1$). Ties in Choose, in the critical path and in the choice of tree are not broken: every resolution is an execution. Runs of Algorithms 3 and 4 are recorded with their numbers of iterations, which the running-time statements bound. Path agents $i_1,\dots,i_k$ are `p 0, …, p (k-1)`.
-- source:
--   arXiv:2606.18665v1, Definitions 2.4, 2.6, 2.9, 2.10, 2.13, 3.1, 4.1 and Algorithms 1–4, pp. 8–14 (PDF equal)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-! # Unitary, basic, simple and height-one allocations; the resent graph; tree reduction

arXiv:2606.18665v1, Definitions 2.4–2.13 (pp. 8–9), Algorithm 1 (p. 10), Definition 3.1
(pp. 10–11), Definition 4.1 and Algorithms 2–4 (pp. 12–14).

Throughout, `I` is a multigraph instance and `U` a fixed choice of unit bundles (Definition 2.2),
computed once in preprocessing (p. 8). An allocation is a function `X : Fin n → Finset (Fin m)`;
whether its bundles are disjoint is part of the predicates below (orientation, basic, …). -/

variable {n m : ℕ} {I : MultigraphInstance n m}

/-- `X_i ∩ E_{i,j} = B`: agent `i` possesses exactly `B` from the goods `E_{i,j}` of the
multigraph `Γ`. -/
def Holds (Γ : Multigraph n m) (X : Alloc n m) (i j : Fin n) (B : Finset (Fin m)) : Prop :=
  X i ∩ Γ.Eij i j = B

section Basic

variable (U : UnitBundles I)

/-- **Definition 2.4.** `X` is unitary for agent `i`: for every `j ≠ i`,
`X_i ∩ E_{i,j} ∈ {a_{i,j}, b_{j,i}, ∅}`, and `v_i(X_i) ≥ v_i(B)` for every unallocated unit bundle
`B` (a unit bundle is unallocated if none of its goods is allocated, footnote 5). -/
def UnitaryFor (X : Alloc n m) (i : Fin n) : Prop :=
  (∀ j, j ≠ i → Holds I.graph X i j (U.a i j) ∨ Holds I.graph X i j (U.b j i) ∨
    Holds I.graph X i j ∅) ∧
  ∀ B, U.IsUnit B → Disjoint B (allocated X) → I.v i B ≤ I.v i (X i)

/-- **Definition 2.4.** `X` is unitary if it is unitary for every agent. -/
def IsUnitary (X : Alloc n m) : Prop :=
  ∀ i, UnitaryFor U X i

/-- **Definition 2.6.** Agent `u` resents agent `v` (`u → v`): `a_{u,v} ≻_u X_u`. -/
def Resents (X : Alloc n m) (u w : Fin n) : Prop :=
  u ≠ w ∧ I.v u (X u) < I.v u (U.a u w)

/-- Agent `w` is resented in `X` (by some agent). -/
def IsResented (X : Alloc n m) (w : Fin n) : Prop :=
  ∃ u, Resents U X u w

/-- **Definition 2.6.** `u` most-resents `w`: `u` resents `w` and `a_{u,w} ⪰_u a_{u,j}` for every
other agent `j`. -/
def MostResents (X : Alloc n m) (u w : Fin n) : Prop :=
  Resents U X u w ∧ ∀ j, j ≠ u → I.v u (U.a u j) ≤ I.v u (U.a u w)

/-- **Definition 2.9.** The resent graph `G_r(X)` (vertices: agents, an arc `i → j` iff `i`
resents `j`) is a forest: its underlying undirected graph has no cycle, and no two agents resent
each other (a 2-cycle). -/
def ResentForest (X : Alloc n m) : Prop :=
  (SimpleGraph.fromRel (Resents U X)).IsAcyclic ∧ ∀ u w, Resents U X u w → ¬ Resents U X w u

/-- **Definition 2.10.** `X` is basic: it is an orientation (in particular a partial allocation),
it is unitary, its resent graph is a forest, and `i → j` implies `X_j = a_{j,i}`. -/
def IsBasic (X : Alloc n m) : Prop :=
  IsOrientation I.graph X ∧ IsUnitary U X ∧ ResentForest U X ∧
  ∀ i j, Resents U X i j → X j = U.a j i

/-- **Definition 2.10.** `X` is height-one: it is basic and every tree of the resent graph has
height at most one, i.e. there is no directed path `u → w → z` of length two. -/
def IsHeightOne (X : Alloc n m) : Prop :=
  IsBasic U X ∧ ∀ u w z, Resents U X u w → ¬ Resents U X w z

/-- Agent `i` holds exactly one unit bundle: `X_i = a_{i,j}` or `X_i = b_{j,i}` for some `j ≠ i`
(the unit bundles agent `i` may hold, Definition 2.4). -/
def HoldsExactlyOneUnit (X : Alloc n m) (i : Fin n) : Prop :=
  ∃ j, j ≠ i ∧ (X i = U.a i j ∨ X i = U.b j i)

/-- Agent `i` receives at most one unit bundle: `X_i = ∅` or she holds exactly one. -/
def HoldsAtMostOneUnit (X : Alloc n m) (i : Fin n) : Prop :=
  X i = ∅ ∨ HoldsExactlyOneUnit U X i

/-- **Definition 2.10.** `X` is simple: it is basic and each agent receives at most one unit
bundle. -/
def IsSimple (X : Alloc n m) : Prop :=
  IsBasic U X ∧ ∀ i, HoldsAtMostOneUnit U X i

/-- **Definition 2.10.** `X` is simple height-one: both simple and height-one. -/
def IsSimpleHeightOne (X : Alloc n m) : Prop :=
  IsSimple U X ∧ IsHeightOne U X

end Basic

/-! ## The sets of Definition 3.1 (pp. 10–11) -/

section Sets

variable (U : UnitBundles I)

/-- `R(X)`, the set of resented agents. -/
noncomputable def resentedSet (X : Alloc n m) : Finset (Fin n) :=
  Finset.univ.filter fun w => IsResented U X w

/-- `R_i(X)`, the set of agents resented by `i`. -/
noncomputable def resentedBy (X : Alloc n m) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => Resents U X i w

/-- `A_i(X) = ⋃_{j : X_i ∩ E_{i,j} = X_j ∩ E_{i,j} = ∅} a_{i,j} ∪
⋃_{j : X_i ∩ E_{i,j} = ∅, X_j ∩ E_{i,j} ≠ ∅} (E_{i,j} \ X_j)`. -/
noncomputable def Aset (X : Alloc n m) (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ X i ∩ I.graph.Eij i j = ∅ ∧ X j ∩ I.graph.Eij i j = ∅).biUnion
      (fun j => U.a i j) ∪
    (Finset.univ.filter fun j =>
        j ≠ i ∧ X i ∩ I.graph.Eij i j = ∅ ∧ (X j ∩ I.graph.Eij i j).Nonempty).biUnion
      (fun j => I.graph.Eij i j \ X j)

/-- `B_i = ⋃_{j ≠ i} b_{j,i}`. -/
noncomputable def Bset (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i).biUnion fun j => U.b j i

/-- `C_i(X) = ⋃_{j ∈ R(X)} a_{i,j}`. -/
noncomputable def Cset (X : Alloc n m) (i : Fin n) : Finset (Fin m) :=
  (resentedSet U X).biUnion fun j => U.a i j

/-- `D_i(X) = ⋃_{j ∈ R(X)} b_{j,i}`. -/
noncomputable def Dset (X : Alloc n m) (i : Fin n) : Finset (Fin m) :=
  (resentedSet U X).biUnion fun j => U.b j i

end Sets

/-! ## Choose and Algorithm 1 (Greedy Orientation), pp. 9–10 -/

section Greedy

variable (U : UnitBundles I)

/-- A unit bundle agent `i` may hold (Definition 2.4: `a_{i,j}` or `b_{j,i}`, `j ≠ i`) that is
unallocated in `X`. -/
def FreeCandidate (X : Alloc n m) (i : Fin n) (B : Finset (Fin m)) : Prop :=
  (∃ j, j ≠ i ∧ (B = U.a i j ∨ B = U.b j i)) ∧ Disjoint B (allocated X)

/-- **Definition 2.13 (Choose).** In the allocation `X` (in which agent `i` holds nothing), `B` is
a value of `Choose(i)`: a most valuable (for `i`) unallocated unit bundle among those agent `i`
may hold. If no such bundle exists (only possible when `n = 1`), `Choose(i) = ∅`. Ties are not
broken: every maximizer is a possible value. -/
def IsChoose (X : Alloc n m) (i : Fin n) (B : Finset (Fin m)) : Prop :=
  ((∃ B', FreeCandidate U X i B') →
      FreeCandidate U X i B ∧ ∀ B', FreeCandidate U X i B' → I.v i B' ≤ I.v i B) ∧
  ((¬ ∃ B', FreeCandidate U X i B') → B = ∅)

/-- **Algorithm 1 (Greedy Orientation).** `Xs t` is the allocation after the first `t` agents
(agents `0, …, t-1` in Lean's indexing) have picked `X_i ← Choose(i)` in order. -/
def GreedyRun (Xs : ℕ → Alloc n m) : Prop :=
  Xs 0 = (fun _ => ∅) ∧
  ∀ t (ht : t < n), ∃ B, IsChoose U (Xs t) ⟨t, ht⟩ B ∧
    Xs (t + 1) = Function.update (Xs t) ⟨t, ht⟩ B

/-- `X` is an output of Algorithm 1. -/
def IsGreedyOutput (X : Alloc n m) : Prop :=
  ∃ Xs, GreedyRun U Xs ∧ X = Xs n

end Greedy

/-! ## Resent trees, critical paths and Algorithms 2–4 (pp. 12–14) -/

section Trees

variable (U : UnitBundles I)

/-- `x` lies in the resent tree rooted at `r` (reachable from `r` along resent arcs). -/
def InTreeOf (X : Alloc n m) (r x : Fin n) : Prop :=
  Relation.ReflTransGen (Resents U X) r x

/-- `H(T) > 1` for the resent tree `T` rooted at `r`: it contains a directed path of length two.
(`H(T)` is the length of a longest path in `T`, p. 12.) -/
def TreeHeightGtOne (X : Alloc n m) (r : Fin n) : Prop :=
  ∃ x y z, InTreeOf U X r x ∧ Resents U X x y ∧ Resents U X y z

/-- `x` is a leaf of the resent graph: it resents nobody. -/
def IsLeafAgent (X : Alloc n m) (x : Fin n) : Prop :=
  ∀ y, ¬ Resents U X x y

/-- **Definition 4.1 (Critical path).** For the tree rooted at the (non-resented) root `r` with
height at least two, `p 0 → p 1 → ⋯ → p (k-1)` (the paper's `i_1 → ⋯ → i_k`, `i_ℓ = p (ℓ-1)`) is a
critical path: it starts at `r`; its second vertex is a non-leaf child `i` of `r` maximizing
`v_r(a_{r,i})` among the non-leaf children; every later vertex is a child of its predecessor `i`
maximizing `v_i(a_{i,j})` (a child `i` most-resents); it ends at a leaf. Its length is at least
two (`k ≥ 3` vertices). -/
def IsCriticalPath (X : Alloc n m) (r : Fin n) (k : ℕ) (p : ℕ → Fin n) : Prop :=
  3 ≤ k ∧ p 0 = r ∧ ¬ IsResented U X r ∧
  (∀ t, t + 1 < k → Resents U X (p t) (p (t + 1))) ∧
  ¬ IsLeafAgent U X (p 1) ∧
  (∀ c, Resents U X r c → ¬ IsLeafAgent U X c → I.v r (U.a r c) ≤ I.v r (U.a r (p 1))) ∧
  (∀ t, 1 ≤ t → t + 1 < k → ∀ c, Resents U X (p t) c →
    I.v (p t) (U.a (p t) c) ≤ I.v (p t) (U.a (p t) (p (t + 1)))) ∧
  IsLeafAgent U X (p (k - 1))

/-- Lines 2–3 of Algorithm 2 (BreakTree) along the path `p 0 → ⋯ → p (k-1)`: the agents of the
path release their bundles, `p t` receives `a_{p t, p (t+1)}` for `t < k - 1`, and the last agent
`p (k-1)` holds nothing (she receives `Choose` next). -/
def breakTreeAssign (X : Alloc n m) (k : ℕ) (p : ℕ → Fin n) : Alloc n m :=
  Function.update
    ((List.range (k - 1)).foldl (fun Z t => Function.update Z (p t) (U.a (p t) (p (t + 1)))) X)
    (p (k - 1)) ∅

/-- **Algorithm 2 (BreakTree).** `BreakTree(X, T)` for the tree `T` rooted at `r` can return the
allocation `X'` and the end vertex `j`: along a critical path `p` of `T`, every agent but the last
gets `a_{p t, p (t+1)}`, and the last agent `j = p (k-1)` gets a value of `Choose(j)`. -/
def BreakTreeStep (X : Alloc n m) (r : Fin n) (X' : Alloc n m) (j : Fin n) : Prop :=
  ∃ k p, IsCriticalPath U X r k p ∧
    ∃ B, IsChoose U (breakTreeAssign U X k p) (p (k - 1)) B ∧
      X' = Function.update (breakTreeAssign U X k p) (p (k - 1)) B ∧ j = p (k - 1)

/-- The first `len` iterations of the while loop of **Algorithm 3 (Reduce Trees)** on input
`(X, r)`: `Xs s` is the allocation and `roots s` the root of the current tree before iteration
`s`; each iteration found `H(T) > 1` and executed `X, j ← BreakTree(X, T)`, `T ←` tree rooted at
`j`. -/
def ReduceTreesPrefix (X : Alloc n m) (r : Fin n) (len : ℕ) (Xs : ℕ → Alloc n m)
    (roots : ℕ → Fin n) : Prop :=
  Xs 0 = X ∧ roots 0 = r ∧
  ∀ s, s < len → TreeHeightGtOne U (Xs s) (roots s) ∧
    BreakTreeStep U (Xs s) (roots s) (Xs (s + 1)) (roots (s + 1))

/-- A complete execution of **Algorithm 3 (Reduce Trees)** on `(X, r)` with `len` iterations of
the while loop, returning `X'`: after the last iteration the current tree has height at most
one. -/
def ReduceTreesRun (X : Alloc n m) (r : Fin n) (X' : Alloc n m) (len : ℕ) : Prop :=
  ∃ Xs roots, ReduceTreesPrefix U X r len Xs roots ∧
    ¬ TreeHeightGtOne U (Xs len) (roots len) ∧ X' = Xs len

/-- The first `len` iterations of the while loop of **Algorithm 4 (Remove Trees)** on input `X`:
before iteration `s` the allocation is `Xs s`; the iteration picks a tree with root `r` (a
non-resented agent) and `H(T) > 1` and runs Reduce Trees on it to completion, with `calls s`
iterations (BreakTree calls). -/
def Alg4Prefix (X : Alloc n m) (len : ℕ) (Xs : ℕ → Alloc n m) (calls : ℕ → ℕ) : Prop :=
  Xs 0 = X ∧
  ∀ s, s < len → ∃ r, ¬ IsResented U (Xs s) r ∧ TreeHeightGtOne U (Xs s) r ∧
    ReduceTreesRun U (Xs s) r (Xs (s + 1)) (calls s)

/-- A complete execution of **Algorithm 4** on `X` returning `X'`: no tree of height more than one
is left. -/
def Alg4Run (X X' : Alloc n m) : Prop :=
  ∃ len Xs calls, Alg4Prefix U X len Xs calls ∧
    (¬ ∃ r, ¬ IsResented U (Xs len) r ∧ TreeHeightGtOne U (Xs len) r) ∧ X' = Xs len

end Trees

end EFXMultigraph


