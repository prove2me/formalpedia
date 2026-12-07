-- Prove2me | Definitions.hex_ad.hex_38.Def_UFThreshold_Decoders
-- name    : UFThreshold_Decoders
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:47.707614+00:00
-- url     : https://prove2.me/theorems/ad384760-1d75-5a71-bb7b-ecd9fbdbd0c7
-- title:
--   Union-find and greedy decoders, extended UF clusters, levels and margins
-- statement:
--   Let $G=(V,E)$ be a graph with a set of **boundary vertices** and a set $A$ of **active detectors**. A UF cluster is a subset of $V\cup E$.
--
--   **Union-find decoder.** Initially there is one cluster $\{v\}$ for each active detector $v$. A cluster is **valid** if it contains a boundary vertex or an even number of active detectors. In each step every invalid cluster grows by a half-edge (it adds all edges incident to its vertices and all vertices incident to its edges), valid clusters stay unchanged, and clusters that share an element are merged, transitively. When all clusters are valid an **erasure decoder** returns, inside every cluster $c$, a set of fully grown edges of $c$ (both endpoints in $c$) whose non-boundary vertices of odd degree are exactly the active detectors of $c$; the correction is the union. The UF decoder **succeeds for a criterion** if the growth stops, an admissible correction exists, and every admissible correction meets the criterion. $T$ is the number of growth steps until all clusters are valid and $S$ the largest number of vertices of a final cluster (both $+\infty$ if the growth never stops).
--
--   **Extended UF clusters.** Given an error configuration $N\subseteq E$ and scale sequences $d_k,b_k$, at step $t$ the relation $\sim_t$ is the least equivalence relation on $V\cup E$ joining two elements that lie in a common UF cluster at step $t$ or in a common level-$k$ cluster of $N$ (its edges and their endpoints), for some $k\ge0$. Its classes are the **extended UF clusters**. Such a class is **level-$k$** if it contains a level-$k$ cluster and no level-$k'$ cluster with $k'>k$, and **stable** if all UF clusters inside it are valid. Its **margin** is at most $m$ if every vertex of it lies within graph distance $m$ of a vertex of a level-$k$ cluster contained in it. The sequence of (19) is
--
--   $$
--   f_0=1,\qquad f_k=1-\sum_{k''=0}^{k-1}\frac{(f_{k''}+1)(d_{k''}+1)}{(f_{k''}+\tfrac12)(d_{k''}+1)+f_{k''}(b_{k''}-1)}\quad(k\ge1).
--   $$
--
--   **Greedy decoder.** Repeatedly pair, among the unpaired active detectors, two at minimal graph distance, or one with a boundary vertex at minimal distance, and add the edges of a shortest path between them to the correction (mod 2). A greedy run may use any tie-breaking rule and any shortest path.
--
--   These are the decoders whose logical error rates and runtime the paper bounds.
--
--   **Formalization Note** Clusters are sets of `V ⊕ Sym2 V`. The UF state after $t$ steps is the $t$-th iterate of the step map. Runs of the greedy decoder are an inductive predicate `GreedyCorrection G bd P K`, one derivation per run; the minimality of each pair is in graph distance `G.edist` ($+\infty$ between components). The syndrome of an edge set $N$ is the set of non-boundary vertices of odd degree in $N$.
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, UF decoder p. 3; parallel runtime pp. 4-5; greedy decoder p. 5; extended UF clusters, Eq. (18) and Lemma 9's sequence (19), pp. 7-8

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering

/-!
Decoders on a graph with boundary vertices (Yoshida, Lake, Yamasaki, arXiv:2602.20238v2):
the union-find (UF) decoder (p. 3), its parallel runtime functional (Theorem 4, pp. 4-5),
extended UF clusters, their levels, stability and margins (Methods, pp. 7-8, Lemma 9), and the
greedy decoder (p. 5).

A decoding graph is a simple graph `G : SimpleGraph V` with a set `bd` of boundary vertices and a
set `A` of active detectors. UF clusters are subsets of `V ∪ E`, encoded as sets of
`Elt V = V ⊕ Sym2 V` (`Sum.inl v` a vertex, `Sum.inr e` an edge of `G`).
-/

set_option autoImplicit false

open scoped ENNReal

namespace UFThreshold

variable {V : Type*} (G : SimpleGraph V)

/-- Elements of `V ∪ E`: a vertex `Sum.inl v` or an edge `Sum.inr e`. -/
abbrev Elt (V : Type*) := V ⊕ Sym2 V

/-- One half-edge growth step of a UF cluster `c ⊆ V ∪ E` (p. 3): add all edges incident to
vertices of `c` and all vertices incident to edges of `c`. -/
def grow (c : Set (Elt V)) : Set (Elt V) :=
  c ∪ {x | ∃ e ∈ G.edgeSet, x = Sum.inr e ∧ ∃ v ∈ e, Sum.inl v ∈ c}
    ∪ {x | ∃ v : V, x = Sum.inl v ∧ ∃ e : Sym2 V, Sum.inr e ∈ c ∧ v ∈ e}

/-- The active detectors contained in a UF cluster. -/
def activeIn (A : Set V) (c : Set (Elt V)) : Set V := {v | Sum.inl v ∈ c ∧ v ∈ A}

/-- A UF cluster is valid if it contains a boundary vertex or an even number of active
detectors (p. 3). -/
def IsValid (bd A : Set V) (c : Set (Elt V)) : Prop :=
  (∃ v ∈ bd, Sum.inl v ∈ c) ∨ Even (activeIn A c).ncard

/-- Merging touching clusters: every cluster is replaced by the union of all clusters reachable
from it through chains of clusters sharing an element. -/
def mergeTouching (S : Set (Set (Elt V))) : Set (Set (Elt V)) :=
  (fun c => ⋃₀ {c' | Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ (a ∩ b).Nonempty) c c'}) '' S

open Classical in
/-- One UF step (p. 3): every invalid cluster grows by a half-edge, valid clusters stay, and then
clusters that touch are merged. -/
noncomputable def ufStep (bd A : Set V) (S : Set (Set (Elt V))) : Set (Set (Elt V)) :=
  mergeTouching ((fun c => if IsValid bd A c then c else grow G c) '' S)

/-- Initial UF clusters: one singleton `{v}` per active detector `v`. -/
def ufInit (A : Set V) : Set (Set (Elt V)) := {c | ∃ v ∈ A, c = {Sum.inl v}}

/-- The set of UF clusters after `t` steps. -/
noncomputable def ufState (bd A : Set V) (t : ℕ) : Set (Set (Elt V)) :=
  (ufStep G bd A)^[t] (ufInit A)

/-- All clusters of a state are valid (the UF growth has stopped). -/
def AllValid (bd A : Set V) (S : Set (Set (Elt V))) : Prop := ∀ c ∈ S, IsValid bd A c

/-- An admissible erasure-decoder output for the final clusters `S` (p. 3, Ref. [51]): a set `K`
of edges, each fully grown inside some cluster (the edge and both its endpoints belong to the
cluster), such that inside every cluster `c` the non-boundary vertices of odd degree in `K ∩ c`
are exactly the active detectors of `c`. -/
def IsAdmissibleCorrection (bd A : Set V) (S : Set (Set (Elt V))) (K : Set (Sym2 V)) : Prop :=
  K ⊆ G.edgeSet ∧ (∀ e ∈ K, ∃ c ∈ S, Sum.inr e ∈ c ∧ ∀ v ∈ e, Sum.inl v ∈ c) ∧
    ∀ c ∈ S, {v | v ∉ bd ∧ Odd {e | e ∈ K ∧ Sum.inr e ∈ c ∧ v ∈ e}.ncard} = activeIn A c

/-- The UF decoder succeeds with respect to a success criterion `ok` on corrections: the growth
stops at some step `T`, an admissible correction exists for the final clusters, and every
admissible correction satisfies `ok`. (The erasure decoder may return any admissible correction.) -/
def UFAllCorrectionsSatisfy (bd A : Set V) (ok : Set (Sym2 V) → Prop) : Prop :=
  ∃ T : ℕ, AllValid bd A (ufState G bd A T) ∧
    (∃ K, IsAdmissibleCorrection G bd A (ufState G bd A T) K) ∧
    ∀ K, IsAdmissibleCorrection G bd A (ufState G bd A T) K → ok K

/-- Number `T` of UF growth steps until all clusters are valid (`⊤` if never). -/
noncomputable def ufSteps (bd A : Set V) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : AllValid bd A (ufState G bd A t)), (t : ℕ∞)

/-- Maximal number `S` of vertices of a final UF cluster (`⊤` if the growth never stops). -/
noncomputable def ufMaxClusterVertices (bd A : Set V) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : AllValid bd A (ufState G bd A t)),
    ⨆ c ∈ ufState G bd A t, (({v : V | Sum.inl v ∈ c}.ncard : ℕ) : ℕ∞)

/-- The syndrome of a set `N` of faulty edges: the non-boundary vertices of odd degree in `N`
(the active detectors produced by the faulty edges). -/
def edgeSyndrome (bd : Set V) (N : Set G.edgeSet) : Set V :=
  {v | v ∉ bd ∧ Odd {e : G.edgeSet | e ∈ N ∧ v ∈ (e : Sym2 V)}.ncard}

/-! ### Extended UF clusters (Methods, pp. 7-8) -/

/-- The elements of `V ∪ E` belonging to a set `C` of edges: its edges and their endpoints. -/
def clusterElts (C : Set G.edgeSet) : Set (Elt V) :=
  {x | ∃ e ∈ C, x = Sum.inr (e : Sym2 V) ∨ ∃ v ∈ (e : Sym2 V), x = Sum.inl v}

/-- The generating relation of `∼_t` (p. 7): two elements in a common UF cluster at step `t`, or
in a common level-`k` cluster of the error configuration `N`, for some `k ≥ 0`. -/
def extRel (d b : ℕ → ℝ) (N : Set G.edgeSet) (bd A : Set V) (t : ℕ) (x y : Elt V) : Prop :=
  (∃ c ∈ ufState G bd A t, x ∈ c ∧ y ∈ c) ∨
    (∃ (k : ℕ) (C : Set G.edgeSet), IsLevelCluster G d b N k C ∧
      x ∈ clusterElts G C ∧ y ∈ clusterElts G C)

/-- An extended UF cluster at step `t`: an equivalence class of `∼_t` (the equivalence closure of
`extRel`) of an element lying in some UF cluster or some level cluster. -/
def IsExtCluster (d b : ℕ → ℝ) (N : Set G.edgeSet) (bd A : Set V) (t : ℕ)
    (X : Set (Elt V)) : Prop :=
  ∃ x : Elt V, (∃ y, extRel G d b N bd A t x y) ∧
    X = {y | Relation.EqvGen (extRel G d b N bd A t) x y}

/-- A level-`k` extended UF cluster at step `t`: it contains a level-`k` cluster of the error
configuration and no level-`k'` cluster with `k' > k`. -/
def IsLevelExtCluster (d b : ℕ → ℝ) (N : Set G.edgeSet) (bd A : Set V) (t k : ℕ)
    (X : Set (Elt V)) : Prop :=
  IsExtCluster G d b N bd A t X ∧
    (∃ C, IsLevelCluster G d b N k C ∧ clusterElts G C ⊆ X) ∧
    ∀ k' > k, ∀ C, IsLevelCluster G d b N k' C → ¬ clusterElts G C ⊆ X

/-- An extended UF cluster is stable at step `t` if all UF clusters it contains are valid. -/
def IsStableExt (bd A : Set V) (t : ℕ) (X : Set (Elt V)) : Prop :=
  ∀ c ∈ ufState G bd A t, c ⊆ X → IsValid bd A c

/-- `m(C̃_t) ≤ m` for a level-`k` extended cluster `X`: every vertex of `X` lies within graph
distance `m` of a vertex of a level-`k` cluster of the error configuration contained in `X`
(the margin measured from the highest-level cluster, p. 4). -/
def MarginLE (d b : ℕ → ℝ) (N : Set G.edgeSet) (k : ℕ) (X : Set (Elt V)) (m : ℝ) : Prop :=
  ∀ v : V, Sum.inl v ∈ X → ∃ C, IsLevelCluster G d b N k C ∧ clusterElts G C ⊆ X ∧
    ∃ u : V, Sum.inl u ∈ clusterElts G C ∧ ∃ n : ℕ, G.edist v u = n ∧ (n : ℝ) ≤ m

/-- The summand of (19): `(φ+1)(d_j+1) / ((φ+1/2)(d_j+1) + φ(b_j-1))`. -/
noncomputable def lemma9Term (d b : ℕ → ℝ) (φ : ℝ) (j : ℕ) : ℝ :=
  (φ + 1) * (d j + 1) / ((φ + 1 / 2) * (d j + 1) + φ * (b j - 1))

/-- Partial sums `Σ_{j<k} term(f_j, j)` of (19). -/
noncomputable def lemma9Partial (d b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => lemma9Partial d b k + lemma9Term d b (1 - lemma9Partial d b k) k

/-- The sequence `f_k` of (19): `f_0 = 1`, `f_k = 1 - Σ_{k''<k} term(f_{k''}, k'')`. -/
noncomputable def lemma9F (d b : ℕ → ℝ) (k : ℕ) : ℝ := 1 - lemma9Partial d b k

/-! ### The greedy decoder (p. 5) -/

/-- Candidate pairs of the greedy decoder with unpaired active set `P`: two distinct unpaired
active detectors, or an unpaired active detector and a boundary vertex. -/
def IsGreedyCandidate (bd P : Set V) (u w : V) : Prop :=
  u ∈ P ∧ ((w ∈ P ∧ w ≠ u) ∨ w ∈ bd)

/-- `GreedyCorrection G bd P K`: some run of the greedy decoder on the unpaired active set `P`
(any tie-breaking rule, any choice of shortest paths) outputs the correction `K`. At each step a
candidate pair at minimal graph distance is paired and the edges of a shortest path between them
are added (mod 2) to the correction. -/
inductive GreedyCorrection (bd : Set V) : Set V → Set (Sym2 V) → Prop
  | done : GreedyCorrection bd ∅ ∅
  | pair {P : Set V} {K : Set (Sym2 V)} (u w : V) (p : G.Walk u w) :
      IsGreedyCandidate bd P u w →
      (∀ u' w', IsGreedyCandidate bd P u' w' → G.edist u w ≤ G.edist u' w') →
      G.Reachable u w → p.length = G.dist u w →
      GreedyCorrection bd (P \ {u, w}) K →
      GreedyCorrection bd P (symmDiff K {e | e ∈ p.edges})

end UFThreshold


