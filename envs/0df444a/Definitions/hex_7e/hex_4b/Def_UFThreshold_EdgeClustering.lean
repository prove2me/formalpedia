-- Prove2me | Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering
-- name    : UFThreshold_EdgeClustering
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:23.666008+00:00
-- url     : https://prove2.me/theorems/7e4b913c-008f-5bbd-a3c8-734e1ef23d0f
-- title:
--   Edge distance, isolation, $(D,B)$-clusters and the residual sets $\mathsf N_k$, $\mathcal N_k$
-- statement:
--   Let $G=(V,E)$ be a simple graph. The **distance** $\operatorname{dist}(e,e')$ between two edges is their graph distance in the line graph $L(G)$, whose vertices are the edges of $G$ and in which two edges are adjacent when they share an endpoint; it is $+\infty$ when no path joins them. For an edge $e$ and a real radius $r$ the **ball** is $B_e(r)=\{e'\in E:\operatorname{dist}(e,e')\le r\}$. A set $C\subseteq E$ has $\operatorname{diam}(C)\le D$ when all its pairs are at distance at most $D$, and $\operatorname{dist}(C,C')>B$ means that every pair $e\in C$, $e'\in C'$ is at distance larger than $B$.
--
--   For $N\subseteq E$:
--
--   1. two edges $e,e'$ are **$(r,R)$-isolated** if $e'\notin B_e(R)\setminus B_e(r)$, and $(r,R)$-linked otherwise;
--   2. an edge $e\in N$ is **$(r,R)$-isolated in $N$** if it is $(r,R)$-isolated from every $e'\in N$;
--   3. a set $C\subseteq N$ is a **$(D,B)$-cluster in $N$** if $\operatorname{diam}(C)\le D$ and $\operatorname{dist}(N\setminus C,C)>B$; its elements are **$(D,B)$-clustered in $N$**.
--
--   Given scale sequences $(d_k)_{k\ge0}$, $(b_k)_{k\ge0}$ (standing hypotheses (S30): both monotonically increasing, $b_k\ge d_k>0$), the **residual sets** are defined by $\mathsf N_0=\mathcal N_0=N$ and
--
--   $$
--   \mathsf N_{k+1}=\mathsf N_k\setminus\{e\in\mathsf N_k: e\ \text{is}\ (d_k,b_k)\text{-clustered in}\ \mathsf N_k\},\qquad
--   \mathcal N_{k+1}=\mathcal N_k\setminus\{e\in\mathcal N_k: e\ \text{is}\ (d_k/2,\,b_k+d_k/2)\text{-isolated in}\ \mathcal N_k\}.
--   $$
--
--   $E_k=\mathsf N_k\setminus\mathsf N_{k+1}$ and $\mathcal E_k=\mathcal N_k\setminus\mathcal N_{k+1}$ are the level-$k$ clustered and isolated edge sets, and a **level-$k$ cluster** of the error configuration $N$ is a nonempty $(d_k,b_k)$-cluster in $\mathsf N_k$. $M_k(e)$ is the family of inclusion-minimal sets $N\subseteq E$ with $e\in\mathcal N_k(N)$. The module also states the **locality condition** $|B_e(r)|\le\Lambda r^\Delta$ (for integer $r\ge1$, Eq. (5), and for real $r>0$, Eq. (S41)), the product $\prod_{j=0}^{k-1}[\Lambda(b_{k-j-1}+d_{k-j-1}/2)^\Delta]^{2^j}$ of (8)/(S42), and the **random faulty-edge model**: a random set $N$ of edges with $\mathbb P[N\supseteq S]\le\tilde p^{|S|}$ for every finite set $S$ of edges.
--
--   These objects carry the error-clustering argument of the paper (Lemmas 6, 7, S8, Propositions S4-S7) and the level structure used by the decoder analysis (Lemma 9).
--
--   **Formalization Note** Edges are elements of the subtype `G.edgeSet`; the edge distance is `G.lineGraph.edist` in $\mathbb N\cup\{\infty\}$, so edges in different components are at distance $+\infty$ (never $0$). Balls are required to be finite in the locality conditions, so $|B_e(r)|$ is a genuine count. In the random model, $\mu$ applied to a set is its outer measure, which is the probability on measurable events.
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Supplementary Information S2, Definitions S2, S3, S5, pp. 17-18; locality condition (5) and random edge sets, Lemma 6, p. 6

import Mathlib

/-!
Edge-level clustering on graphs (Yoshida, Lake, Yamasaki, *Proof of a finite threshold for the
union-find decoder*, arXiv:2602.20238v2, Supplementary Information S2, Definitions S2, S3, S5,
pp. 17-18; Lemma 6's locality condition (5), p. 6, and the random edge-set model of Lemma 6 / Eq. (4)).

Graphs are simple graphs `G : SimpleGraph V` on an arbitrary vertex type. Edges are the elements
of the subtype `G.edgeSet`. The distance between two edges is the graph distance in the line graph
`G.lineGraph`, taken in `ℕ∞` (`⊤` when no path joins them), so "no path" is never read as distance 0.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace UFThreshold

variable {V : Type*} (G : SimpleGraph V)

/-- Definition S2.3: the distance between two edges, i.e. the line-graph distance, in `ℕ∞`
(`⊤` if the two edges lie in different components). -/
noncomputable def edgeDist (e e' : G.edgeSet) : ℕ∞ := G.lineGraph.edist e e'

/-- `dist(e, e') ≤ r` for a real radius `r`: the edge distance is finite and at most `r`. -/
def EdgeDistLE (e e' : G.edgeSet) (r : ℝ) : Prop :=
  ∃ n : ℕ, edgeDist G e e' = n ∧ (n : ℝ) ≤ r

/-- Definition S2.5: the ball `B_e(r) = {e' | dist(e, e') ≤ r}` of edges (real radius). -/
def edgeBall (e : G.edgeSet) (r : ℝ) : Set G.edgeSet := {e' | EdgeDistLE G e e' r}

/-- Definition S2.6: `diam(C) ≤ D`, i.e. every two edges of `C` are at distance at most `D`. -/
def DiamLE (C : Set G.edgeSet) (D : ℝ) : Prop :=
  ∀ e ∈ C, ∀ e' ∈ C, EdgeDistLE G e e' D

/-- Definition S2.4: `dist(C, C') > B`, i.e. every pair `e ∈ C`, `e' ∈ C'` is at distance
strictly larger than `B` (the minimum over an empty set counts as `+∞`). -/
def SetDistGT (C C' : Set G.edgeSet) (B : ℝ) : Prop :=
  ∀ e ∈ C, ∀ e' ∈ C', ¬ EdgeDistLE G e e' B

/-- Definition S3.1: `e` and `e'` are `(r, R)`-isolated if `e' ∉ B_e(R) \ B_e(r)`;
otherwise they are `(r, R)`-linked. -/
def IsolatedPair (r R : ℝ) (e e' : G.edgeSet) : Prop :=
  ¬ (e' ∈ edgeBall G e R ∧ e' ∉ edgeBall G e r)

/-- Definition S3.2: an edge `e ∈ N` is `(r, R)`-isolated in `N` if it is `(r, R)`-isolated from
every `e' ∈ N`. -/
def IsIsolatedIn (N : Set G.edgeSet) (r R : ℝ) (e : G.edgeSet) : Prop :=
  e ∈ N ∧ ∀ e' ∈ N, IsolatedPair G r R e e'

/-- Definition S3.3: the set `N` is `(r, R)`-isolated if every element is `(r, R)`-isolated in `N`. -/
def IsIsolatedSet (N : Set G.edgeSet) (r R : ℝ) : Prop :=
  ∀ e ∈ N, IsIsolatedIn G N r R e

/-- Definition S3.4: `C ⊆ N` is a `(D, B)`-cluster in `N` if `diam(C) ≤ D` and
`dist(N \ C, C) > B`. -/
def IsClusterIn (N : Set G.edgeSet) (D B : ℝ) (C : Set G.edgeSet) : Prop :=
  C ⊆ N ∧ DiamLE G C D ∧ SetDistGT G (N \ C) C B

/-- Definition S3.4: an edge is `(D, B)`-clustered in `N` if it belongs to a `(D, B)`-cluster in `N`. -/
def IsClusteredIn (N : Set G.edgeSet) (D B : ℝ) (e : G.edgeSet) : Prop :=
  ∃ C, IsClusterIn G N D B C ∧ e ∈ C

/-- Definition S5, (S30): the standing hypotheses on the scale sequences: `d_k`, `b_k`
monotonically increasing with `b_k ≥ d_k > 0`. -/
def ScaleSeq (d b : ℕ → ℝ) : Prop :=
  Monotone d ∧ Monotone b ∧ ∀ k, 0 < d k ∧ d k ≤ b k

/-- Definition S5, (S31)-(S32): the level-`k` residual set `N_k` of unclustered edges
(sans-serif `N_k` in the paper): `N_0 = N`, `N_{k+1} = N_k \ {e ∈ N_k | e is (d_k, b_k)-clustered in N_k}`. -/
def unclustered (d b : ℕ → ℝ) (N : Set G.edgeSet) : ℕ → Set G.edgeSet
  | 0 => N
  | k + 1 => unclustered d b N k \ {e | IsClusteredIn G (unclustered d b N k) (d k) (b k) e}

/-- Definition S5, (S31), (S33): the level-`k` residual set `𝒩_k` of non-isolated edges
(calligraphic `𝒩_k` in the paper): `𝒩_0 = N`,
`𝒩_{k+1} = 𝒩_k \ {e ∈ 𝒩_k | e is (d_k/2, b_k + d_k/2)-isolated in 𝒩_k}`. -/
def nonIsolated (d b : ℕ → ℝ) (N : Set G.edgeSet) : ℕ → Set G.edgeSet
  | 0 => N
  | k + 1 => nonIsolated d b N k \ {e | IsIsolatedIn G (nonIsolated d b N k) (d k / 2) (b k + d k / 2) e}

/-- Definition S5, (S34): the level-`k` clustered edge set `E_k = N_k \ N_{k+1}`. -/
def clusteredAt (d b : ℕ → ℝ) (N : Set G.edgeSet) (k : ℕ) : Set G.edgeSet :=
  {e | e ∈ unclustered G d b N k ∧ IsClusteredIn G (unclustered G d b N k) (d k) (b k) e}

/-- Definition S5, (S35): the level-`k` isolated edge set `ℰ_k = 𝒩_k \ 𝒩_{k+1}`. -/
def isolatedAt (d b : ℕ → ℝ) (N : Set G.edgeSet) (k : ℕ) : Set G.edgeSet :=
  {e | IsIsolatedIn G (nonIsolated G d b N k) (d k / 2) (b k + d k / 2) e}

/-- A level-`k` cluster of the error configuration `N` (Methods p. 6, Definition S5 and
Proposition S6): a nonempty `(d_k, b_k)`-cluster in the residual set `N_k`; these clusters
partition `E_k`. -/
def IsLevelCluster (d b : ℕ → ℝ) (N : Set G.edgeSet) (k : ℕ) (C : Set G.edgeSet) : Prop :=
  IsClusterIn G (unclustered G d b N k) (d k) (b k) C ∧ C.Nonempty

/-- Lemma S8: `M_k(e)`, the inclusion-minimal edge sets `N` implying `e ∈ 𝒩_k`:
`e ∈ 𝒩_k(N)` and `e ∉ 𝒩_k(N')` for every proper subset `N' ⊊ N`. -/
def minimalConfigs (d b : ℕ → ℝ) (k : ℕ) (e : G.edgeSet) : Set (Set G.edgeSet) :=
  {N | e ∈ nonIsolated G d b N k ∧ ∀ N', N' ⊂ N → e ∉ nonIsolated G d b N' k}

/-- The locality condition (5) of Lemma 6: `|B_e(r)| ≤ Λ r^Δ` for every edge `e` and every
integer `r ≥ 1` (balls are required to be finite, so the cardinality is a genuine count). -/
def LocalityBound (Λ Δ : ℝ) : Prop :=
  ∀ (e : G.edgeSet) (r : ℕ), 0 < r →
    (edgeBall G e r).Finite ∧ ((edgeBall G e r).ncard : ℝ) ≤ Λ * (r : ℝ) ^ Δ

/-- The locality condition (S41) of Lemma S8: `|B_e(r)| ≤ Λ r^Δ` for every edge `e` and every
real `r > 0` (balls finite). -/
def LocalityBoundReal (Λ Δ : ℝ) : Prop :=
  ∀ (e : G.edgeSet) (r : ℝ), 0 < r →
    (edgeBall G e r).Finite ∧ ((edgeBall G e r).ncard : ℝ) ≤ Λ * r ^ Δ

/-- The right-hand side of (8) / (S42) without the factor `p̃^{2^k}`:
`∏_{j=0}^{k-1} [Λ (b_{k-j-1} + d_{k-j-1}/2)^Δ]^{2^j}` (empty product `1` at `k = 0`). -/
noncomputable def clusterProduct (Λ Δ : ℝ) (d b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (Λ * (b (k - j - 1) + d (k - j - 1) / 2) ^ Δ) ^ (2 ^ j)

/-- The random faulty-edge model of Lemma 6 (and Eq. (4)): a random edge set `N : Ω → Set E` on a
probability space such that `P[N ⊇ S] ≤ p̃^{|S|}` for every finite set `S` of edges.
`μ` applied to a set is its outer measure; on measurable events it is the probability. -/
def HasEdgeRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → Set G.edgeSet)
    (p : ℝ) : Prop :=
  ∀ S : Finset G.edgeSet, μ {ω | (↑S : Set G.edgeSet) ⊆ N ω} ≤ ENNReal.ofReal (p ^ S.card)

end UFThreshold


