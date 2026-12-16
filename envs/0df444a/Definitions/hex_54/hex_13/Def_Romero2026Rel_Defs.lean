-- Prove2me | Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
-- name    : Romero2026Rel_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T17:53:20.211609+00:00
-- url     : https://prove2.me/theorems/54138741-6f47-588f-8b40-2737671b44a1
-- title:
--   Classes C_{n,m}, the Marshall-Olkin shock model, Omega-reliability, the adjacent-pair model Omega^(2), theta-graphs and barbells
-- statement:
--   ConnClass n m is the set of connected simple graphs on vertex set Fin n with exactly m edges (labelled graphs). A shock model Omega assigns to each graph a finite family Omega(G) of edge sets (shocks); each shock occurs independently with probability 1 - p and deletes its edges. afterShocks G A deletes every edge of every shock in A. relΩ S G p = sum over subfamilies A of S with afterShocks G A connected of (1 - p)^|A| p^(|S| - |A|), the probability that the surviving graph is connected. ck S G k counts the k-element subfamilies whose deletion leaves G connected. UniformlyMostRel (Definition 1): G is in the class and beats every H in the class for every p in (0, 1). LocallyMostRelNearOne / NearZero (Definition 2): G beats each H on some (1 - delta, 1), resp. (0, delta). shocks2 G is Omega^(2)(G), all pairs {e, f} of distinct edges with a common vertex; numShocks2 G = N(G) and c1 G = c_1(G). UniformlyMost2Rel is UniformlyMostRel for Omega^(2). IsThetaGraph: three internally disjoint, edge-disjoint u-v paths covering every vertex and edge; ContainsTheta: three such paths exist (a theta-subgraph); IsBarbellGraph: two vertex-disjoint cycles joined by a path, covering every vertex and edge.
-- source:
--   P. Romero, Uniform reliability under dependent failures, arXiv:2612.20479 (2026), Sections 1, 2 and 4

import Mathlib

/-!
# Uniform reliability under dependent failures (Romero 2026, arXiv:2612.20479)

Definitions for the Marshall-Olkin shock model of dependent edge failures on connected
simple graphs with vertex set `Fin n`.

* `ConnClass n m` is the class `𝒞_{n,m}` of connected simple graphs on `n` vertices with
  `m` edges (Section 1).
* A shock model `Ω` assigns to each graph a finite collection `Ω G` of edge sets (shocks).
  Every shock occurs independently before time `1` with probability `1 - p`, and the edges of
  occurred shocks are deleted (Section 2). `relΩ (Ω G) G p` is the probability that the
  surviving graph is connected, written as the sum over the set `A` of occurred shocks of
  `(1 - p)^|A| p^(|Ω G| - |A|)` (the law of the random set `X_G` in the proof of Lemma 5).
* `shocks2 G` is the model `Ω^{(2)}(G)`: all pairs of distinct adjacent edges (Section 4).
  `numShocks2 G = N(G)` and `c1 G` is the number of single shocks whose deletion leaves `G`
  connected.
* `UniformlyMostRel`, `LocallyMostRelNearOne`, `LocallyMostRelNearZero` are Definitions 1
  and 2; `UniformlyMost2Rel` is the case `Ω = Ω^{(2)}`.
* `IsThetaGraph`, `IsBarbellGraph`, `ContainsTheta` describe θ-graphs, barbell graphs and
  graphs containing a θ-subgraph (Section 4).
-/

open Finset

noncomputable section

namespace Romero2026Rel

open Classical

variable {V : Type*}

/-- The class `𝒞_{n,m}` of connected simple graphs on vertex set `Fin n` with `m` edges. -/
def ConnClass (n m : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | G.Connected ∧ G.edgeSet.ncard = m}

/-- Degree of a vertex, as the cardinality of its neighbour set. -/
def deg (G : SimpleGraph V) (v : V) : ℕ := (G.neighborSet v).ncard

/-- The graph obtained from `G` by deleting every edge of every shock in `A`. -/
def afterShocks (G : SimpleGraph V) (A : Finset (Finset (Sym2 V))) : SimpleGraph V :=
  G.deleteEdges (↑(A.biUnion id) : Set (Sym2 V))

/-- `Ω`-reliability of `G` at `p` for the collection of shocks `S = Ω(G)`: each shock occurs
independently with probability `1 - p`, and the value is the probability that `G` minus the
edges of the occurred shocks is connected. -/
def relΩ (S : Finset (Finset (Sym2 V))) (G : SimpleGraph V) (p : ℝ) : ℝ :=
  ∑ A ∈ S.powerset,
    if (afterShocks G A).Connected then (1 - p) ^ A.card * p ^ (S.card - A.card) else 0

/-- `c_k(G)`: the number of `k`-element sets of shocks whose occurrence leaves `G` connected. -/
def ck (S : Finset (Finset (Sym2 V))) (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ((S.powersetCard k).filter (fun A => (afterShocks G A).Connected)).card

/-- Definition 1: `G` is uniformly most `Ω`-reliable in `𝒞_{n,m}`. -/
def UniformlyMostRel (n m : ℕ) (Ω : SimpleGraph (Fin n) → Finset (Finset (Sym2 (Fin n))))
    (G : SimpleGraph (Fin n)) : Prop :=
  G ∈ ConnClass n m ∧ ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ H ∈ ConnClass n m, relΩ (Ω H) H p ≤ relΩ (Ω G) G p

/-- Definition 2: `G` is locally most `Ω`-reliable near `1`. -/
def LocallyMostRelNearOne (n m : ℕ) (Ω : SimpleGraph (Fin n) → Finset (Finset (Sym2 (Fin n))))
    (G : SimpleGraph (Fin n)) : Prop :=
  G ∈ ConnClass n m ∧ ∀ H ∈ ConnClass n m, ∃ δ > (0 : ℝ),
    ∀ p ∈ Set.Ioo (1 - δ) 1, relΩ (Ω H) H p ≤ relΩ (Ω G) G p

/-- Definition 2: `G` is locally most `Ω`-reliable near `0`. -/
def LocallyMostRelNearZero (n m : ℕ) (Ω : SimpleGraph (Fin n) → Finset (Finset (Sym2 (Fin n))))
    (G : SimpleGraph (Fin n)) : Prop :=
  G ∈ ConnClass n m ∧ ∀ H ∈ ConnClass n m, ∃ δ > (0 : ℝ),
    ∀ p ∈ Set.Ioo 0 δ, relΩ (Ω H) H p ≤ relΩ (Ω G) G p

/-- The model `Ω^{(2)}(G)`: all sets `{e, f}` of two distinct edges of `G` with a common
vertex. -/
def shocks2 (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Finset (Finset (Sym2 V)) :=
  (Finset.univ : Finset (Finset (Sym2 V))).filter fun S =>
    ∃ e f, e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧ (∃ v, v ∈ e ∧ v ∈ f) ∧ S = {e, f}

/-- `N(G) = |Ω^{(2)}(G)|`. -/
def numShocks2 (G : SimpleGraph V) [Fintype V] [DecidableEq V] : ℕ := (shocks2 G).card

/-- `c_1(G)` for the model `Ω^{(2)}`. -/
def c1 (G : SimpleGraph V) [Fintype V] [DecidableEq V] : ℕ := ck (shocks2 G) G 1

/-- Uniformly most `2`-reliable graphs: uniformly most `Ω^{(2)}`-reliable. -/
def UniformlyMost2Rel (n m : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  UniformlyMostRel n m (fun H => shocks2 H) G

/-- Three `u`-`v` paths that are pairwise edge-disjoint and meet only at `u` and `v`. -/
def ThetaPaths (G : SimpleGraph V) {u v : V} (P Q R : G.Walk u v) : Prop :=
  u ≠ v ∧ P.IsPath ∧ Q.IsPath ∧ R.IsPath ∧
  (∀ w, w ∈ P.support → w ∈ Q.support → w = u ∨ w = v) ∧
  (∀ w, w ∈ P.support → w ∈ R.support → w = u ∨ w = v) ∧
  (∀ w, w ∈ Q.support → w ∈ R.support → w = u ∨ w = v) ∧
  (∀ e, e ∈ P.edges → e ∉ Q.edges) ∧ (∀ e, e ∈ P.edges → e ∉ R.edges) ∧
  (∀ e, e ∈ Q.edges → e ∉ R.edges)

/-- `G` is a θ-graph: it consists of three internally disjoint parallel paths with common
endpoints (every vertex and every edge of `G` lies on one of them). -/
def IsThetaGraph (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (P Q R : G.Walk u v), ThetaPaths G P Q R ∧
    (∀ w, w ∈ P.support ∨ w ∈ Q.support ∨ w ∈ R.support) ∧
    (∀ e, e ∈ G.edgeSet ↔ (e ∈ P.edges ∨ e ∈ Q.edges ∨ e ∈ R.edges))

/-- `G` contains a θ-subgraph (three internally disjoint paths between two vertices). For a
connected graph with cyclomatic number two this says that `G` is a θ-graph with trees
attached to its vertices. -/
def ContainsTheta (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (P Q R : G.Walk u v), ThetaPaths G P Q R

/-- `G` is a barbell graph: two vertex-disjoint cycles joined by a path (every vertex and
every edge of `G` lies on one of them). -/
def IsBarbellGraph (G : SimpleGraph V) : Prop :=
  ∃ (a b : V) (C₁ : G.Walk a a) (C₂ : G.Walk b b) (P : G.Walk a b),
    C₁.IsCycle ∧ C₂.IsCycle ∧ P.IsPath ∧
    (∀ w, w ∈ C₁.support → w ∉ C₂.support) ∧
    (∀ w, w ∈ P.support → w ∈ C₁.support → w = a) ∧
    (∀ w, w ∈ P.support → w ∈ C₂.support → w = b) ∧
    (∀ w, w ∈ C₁.support ∨ w ∈ C₂.support ∨ w ∈ P.support) ∧
    (∀ e, e ∈ G.edgeSet ↔ (e ∈ C₁.edges ∨ e ∈ C₂.edges ∨ e ∈ P.edges))

end Romero2026Rel

end


