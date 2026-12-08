-- Prove2me | Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering
-- name    : ParSparseBlossom_Clustering
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:19.207513+00:00
-- url     : https://prove2.me/theorems/03edfd4b-0992-527c-8ac1-90b564d9107c
-- title:
--   Weighted detector graphs, the edge metric $d_E$, $(d,b)$-clusters and the level sets $N_k$, $\mathcal N_k$
-- statement:
--   A **weighted graph with boundary** $W=(G,w,V_{bd})$ is a simple graph $G=(V,E)$, an edge weight $w$ and a set $V_{bd}$ of boundary vertices; `PosWeights` is $w(e)>0$ on every edge (S1), and `EvenWeights` the scaling of p. 4: every weight is $2m$ with $m\ge1$ an integer. $w_{\max}$, $w_{\min}$ are the largest and smallest edge weights.
--
--   The **vertex distance** $d_V(u,v)$ is the least total weight of a walk from $u$ to $v$ ($+\infty$ if none). The **edge distance** (Definition S1) is
--   $$d_E(e,e')=\min_{v\in e,\,v'\in e'}d_V(v,v')+\frac{w(e)+w(e')}{2}\,(1-\delta_{e,e'}).$$
--   Balls $B_v(r)$, $B_e(r)$, diameters and set distances follow Definitions S3 and S6; the distance from a set to the empty set is $+\infty$. For $D\subseteq V$ (Definition S4) and $N\subseteq E$ (Definition S7): two elements are $(r,R)$-isolated if the second is not in $B(R)\setminus B(r)$ of the first; an element of $D$ (resp. $N$) is $(r,R)$-isolated in it if it is isolated from every element; $C\subseteq D$ is a $(d,b)$-cluster in $D$ if $\operatorname{diam}(C)\le d$ and $d_C(D\setminus C,C)>b$; an element is $(d,b)$-clustered if it lies in such a cluster.
--
--   For scale sequences $(d_k),(b_k)$, $k\ge1$ (standing hypotheses (S37)/(S47), `ScaleSeq`: increasing, $b_k\ge d_k>0$), the **clustered sets** $D_1=D$, $D_{k+1}=D_k\setminus\{v:(d_k,b_k)\text{-clustered in }D_k\}$ and **isolated sets** $\mathcal D_1=D$, $\mathcal D_{k+1}=\mathcal D_k\setminus\{v:(d_k/2,b_k+d_k/2)\text{-isolated in }\mathcal D_k\}$ (Definition S5), and their edge versions $N_k$ (roman, `eResid`) and $\mathcal N_k$ (calligraphic, `eIsol`) (Definition S8). A **level-$k$ error cluster** $N_{k,i}$ is a nonempty $(d^E_k,b^E_k)_E$-cluster in $N_k$. $M_k(e)$ is the family of inclusion-minimal $N$ with $e\in\mathcal N_k(N)$ (Lemma S13). The **locality condition** $|B_e(r)|\le A(1+\Lambda r)^\Delta$ is stated for integer $r\ge0$ (`LocalityNat`, as printed in (S95)) and for real $r\ge0$ (`LocalityReal`, (12)/(S74)). `clusterProd` is $\prod_{j=0}^{k-2}[A(1+\Lambda(b_{k-j-1}+d_{k-j-1}/2))^\Delta]^{2^j}$.
--
--   The detection events induced by $N$ are the non-boundary vertices of odd degree in $N$ (`syndrome`). An edge set $M$ is a **minimum-weight embedded matching** for $D$ (`IsMWEM`, p. 3) if its odd-degree non-boundary vertices are exactly $D$ and no edge set with this property has smaller total weight. $P(C)=(D\cup V_{bd})\cap\bigcup_{e\in C}\partial e$ (Definition S28) and $\hat D_k=(D\cup V_{bd})\cap\bigcup_{e\in N_k}\partial e$ (S151). A distribution $\mu$ of $N$ has **edge rate** $\tilde p$ if $\mu(N\supseteq S)\le\tilde p^{|S|}$ for every $S\subseteq E$ (S2).
--
--   **Formalization Note** Edges are elements of `G.edgeSet`. Distances are in $[0,\infty]$; "$d\le r$" for a real radius means finite and at most $r$. Scale sequences are indexed from $k=1$ as in the paper; index $0$ repeats index $1$ and is never used.
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Sec. S1 notation (S1)-(S3), p. 17; Definitions S1, S3-S8, pp. 19-21; Lemma S13, p. 23; locality condition (12)/(S74)/(S95), pp. 10, 23, 25; Definition S28 and (S151), p. 32

import Mathlib

/-!
Weighted detector graphs, vertex and edge metrics, isolation and clustering, the level-`k`
residual sets and the random faulty-edge model (Mikami, Yamasaki, *Sparse-Blossom Decoding in
`o(1)` Time*, arXiv:2609.12262v1, Supplementary Information: notation (S1)-(S3), p. 17;
Definitions S1, S3-S8, pp. 19-21; Lemma S13's minimal configurations, p. 23; locality condition
(12)/(S74)/(S95), pp. 10, 23, 25; Definition S28 and (S151), p. 32).

**Graphs.** A weighted graph with boundary is a simple graph `G` on a vertex type `V`, an edge
weight `w : Sym2 V → ℝ`, and a set `bd` of boundary vertices. Edges are the elements of the subtype
`G.edgeSet`. Positivity of the weights (S1) is the predicate `PosWeights`, and the even positive
integer scaling of p. 4 is `EvenWeights`; theorems assume them explicitly.

**Distances.** The vertex distance `d_V(u, v)` is the infimum over walks of the sum of the edge
weights, taken in `ℝ≥0∞`, so it is `+∞` (`⊤`) between different connected components and never
reads "no path" as `0`. The edge distance is Definition S1:
`d_E(e, e') = min_{v ∈ e, v' ∈ e'} d_V(v, v') + (w(e) + w(e'))/2` for `e ≠ e'`, and `0` for
`e = e'`. A comparison `d ≤ r` with a real radius `r` is `DLE d r`: `d` is finite and its real
value is at most `r` (so it is false for `r < 0`). Following Sec. S2, the distance from a set
to the empty set is `+∞`: `dist(C, C') > b` is stated as "every pair is farther than `b`", and
`diam(C) ≤ d` as "every pair is within `d`".

**Levels.** Scale sequences `d, b : ℕ → ℝ` are indexed by the level `k ≥ 1` (the paper's
indexing starts at `k = 1`); the value at index `0` is never used. The residual sets are
`N_1 = 𝒩_1 = N` and (S48)-(S52); `eResid` is the roman (clustered/residual) `N_k`, `eIsol` the
calligraphic (isolated) `𝒩_k`. Index `0` of both recursions is set equal to index `1` (`N`).
-/

set_option autoImplicit false

open scoped ENNReal

namespace ParSparseBlossom

/-- A weighted graph with boundary vertices (Sec. S1 notation (S1), p. 17): a simple graph, an
edge weight, and the set `V_bd` of boundary vertices. -/
structure WGraph (V : Type*) where
  G : SimpleGraph V
  w : Sym2 V → ℝ
  bd : Set V

/-- `DLE d r`: the extended distance `d` is finite and at most the real radius `r`. -/
def DLE (x : ℝ≥0∞) (r : ℝ) : Prop := x ≠ ⊤ ∧ x.toReal ≤ r

namespace WGraph

variable {V : Type*} (W : WGraph V)

/-- Weighted length of a walk: the sum of the weights of its edges. -/
noncomputable def walkLength {u v : V} (p : W.G.Walk u v) : ℝ := (p.edges.map W.w).sum

/-- The vertex distance `d_V(u, v)`: shortest weighted path length, `⊤` if no walk exists. -/
noncomputable def vdist (u v : V) : ℝ≥0∞ :=
  ⨅ p : W.G.Walk u v, ENNReal.ofReal (W.walkLength p)

open Classical in
/-- Definition S1, (S15): the edge distance
`d_E(e, e') = min_{v ∈ e, v' ∈ e'} d_V(v, v') + (w(e) + w(e'))/2 · (1 - δ_{e,e'})`. -/
noncomputable def edist (e e' : W.G.edgeSet) : ℝ≥0∞ :=
  if e = e' then 0 else
    (⨅ (v : V) (_ : v ∈ (e : Sym2 V)) (v' : V) (_ : v' ∈ (e' : Sym2 V)), W.vdist v v') +
      ENNReal.ofReal ((W.w e + W.w e') / 2)

/-- The largest edge weight `w_max` (S1) (`0` for a graph without edges). -/
noncomputable def wmax : ℝ := ⨆ e : W.G.edgeSet, W.w e

/-- The smallest edge weight `w_min` (S1) (`0` for a graph without edges). -/
noncomputable def wmin : ℝ := ⨅ e : W.G.edgeSet, W.w e

/-- Positive edge weights `w(e) > 0` (S1). -/
def PosWeights : Prop := ∀ e ∈ W.G.edgeSet, 0 < W.w e

/-- Even positive integer weights (p. 4; Definition S17): every edge weight is `2m` with
`m ≥ 1` a natural number. -/
def EvenWeights : Prop := ∀ e ∈ W.G.edgeSet, ∃ m : ℕ, 1 ≤ m ∧ W.w e = 2 * (m : ℝ)

/-! ### Vertex notions (Definitions S3-S5) -/

/-- (S34): the ball `B_v(r) = {v' | d_V(v, v') ≤ r}`. -/
def vball (v : V) (r : ℝ) : Set V := {v' | DLE (W.vdist v v') r}

/-- (S35): `diam_V(C) ≤ d`, every two vertices of `C` within distance `d`. -/
def VDiamLE (C : Set V) (d : ℝ) : Prop := ∀ u ∈ C, ∀ v ∈ C, DLE (W.vdist u v) d

/-- (S33): `d_{C_V}(C, C') > b`, every pair `u ∈ C`, `v ∈ C'` farther than `b`
(`+∞` if one set is empty). -/
def VSetDistGT (C C' : Set V) (b : ℝ) : Prop := ∀ u ∈ C, ∀ v ∈ C', ¬ DLE (W.vdist u v) b

/-- Definition S4: `v, v'` are `(r, R)_V`-isolated if `v' ∉ B_v(R) \ B_v(r)`. -/
def VIsolatedPair (r R : ℝ) (v v' : V) : Prop := ¬ (v' ∈ W.vball v R ∧ v' ∉ W.vball v r)

/-- Definition S4: `v ∈ D` is `(r, R)_V`-isolated in `D`. -/
def VIsolatedIn (D : Set V) (r R : ℝ) (v : V) : Prop :=
  v ∈ D ∧ ∀ v' ∈ D, W.VIsolatedPair r R v v'

/-- Definition S4, (S36): `C ⊆ D` is a `(d, b)_V`-cluster in `D`. -/
def VIsCluster (D : Set V) (d b : ℝ) (C : Set V) : Prop :=
  C ⊆ D ∧ W.VDiamLE C d ∧ W.VSetDistGT (D \ C) C b

/-- Definition S4: `v` is `(d, b)_V`-clustered in `D`. -/
def VClustered (D : Set V) (d b : ℝ) (v : V) : Prop := ∃ C, W.VIsCluster D d b C ∧ v ∈ C

/-- Definition S5, (S38)-(S41): the level-`k` clustered set `D_k` of vertices. -/
def vResid (d b : ℕ → ℝ) (D : Set V) : ℕ → Set V
  | 0 => D
  | 1 => D
  | k + 2 => vResid d b D (k + 1) \
      {v | W.VClustered (vResid d b D (k + 1)) (d (k + 1)) (b (k + 1)) v}

/-- Definition S5, (S38), (S40), (S42): the level-`k` isolated set `𝒟_k` of vertices. -/
def vIsol (d b : ℕ → ℝ) (D : Set V) : ℕ → Set V
  | 0 => D
  | 1 => D
  | k + 2 => vIsol d b D (k + 1) \
      {v | W.VIsolatedIn (vIsol d b D (k + 1)) (d (k + 1) / 2) (b (k + 1) + d (k + 1) / 2) v}

/-! ### Edge notions (Definitions S6-S8) -/

/-- (S44): the ball `B_e(r) = {e' | d_E(e, e') ≤ r}`. -/
def eball (e : W.G.edgeSet) (r : ℝ) : Set W.G.edgeSet := {e' | DLE (W.edist e e') r}

/-- (S45): `diam_E(C) ≤ d`. -/
def EDiamLE (C : Set W.G.edgeSet) (d : ℝ) : Prop := ∀ e ∈ C, ∀ e' ∈ C, DLE (W.edist e e') d

/-- (S43): `d_{C_E}(C, C') > b` (`+∞` if one set is empty). -/
def ESetDistGT (C C' : Set W.G.edgeSet) (b : ℝ) : Prop :=
  ∀ e ∈ C, ∀ e' ∈ C', ¬ DLE (W.edist e e') b

/-- Definition S7: `e, e'` are `(r, R)_E`-isolated if `e' ∉ B_e(R) \ B_e(r)`. -/
def EIsolatedPair (r R : ℝ) (e e' : W.G.edgeSet) : Prop :=
  ¬ (e' ∈ W.eball e R ∧ e' ∉ W.eball e r)

/-- Definition S7: `e ∈ N` is `(r, R)_E`-isolated in `N`. -/
def EIsolatedIn (N : Set W.G.edgeSet) (r R : ℝ) (e : W.G.edgeSet) : Prop :=
  e ∈ N ∧ ∀ e' ∈ N, W.EIsolatedPair r R e e'

/-- Definition S7, (S46): `C ⊆ N` is a `(d, b)_E`-cluster in `N`. -/
def EIsCluster (N : Set W.G.edgeSet) (d b : ℝ) (C : Set W.G.edgeSet) : Prop :=
  C ⊆ N ∧ W.EDiamLE C d ∧ W.ESetDistGT (N \ C) C b

/-- Definition S7: `e` is `(d, b)_E`-clustered in `N`. -/
def EClustered (N : Set W.G.edgeSet) (d b : ℝ) (e : W.G.edgeSet) : Prop :=
  ∃ C, W.EIsCluster N d b C ∧ e ∈ C

/-- Definition S8, (S48), (S49), (S51): the level-`k` clustered (residual) edge set `N_k`
(roman `N` in the paper). -/
def eResid (d b : ℕ → ℝ) (N : Set W.G.edgeSet) : ℕ → Set W.G.edgeSet
  | 0 => N
  | 1 => N
  | k + 2 => eResid d b N (k + 1) \
      {e | W.EClustered (eResid d b N (k + 1)) (d (k + 1)) (b (k + 1)) e}

/-- Definition S8, (S48), (S50), (S52): the level-`k` isolated edge set `𝒩_k`
(calligraphic `𝒩` in the paper). -/
def eIsol (d b : ℕ → ℝ) (N : Set W.G.edgeSet) : ℕ → Set W.G.edgeSet
  | 0 => N
  | 1 => N
  | k + 2 => eIsol d b N (k + 1) \
      {e | W.EIsolatedIn (eIsol d b N (k + 1)) (d (k + 1) / 2) (b (k + 1) + d (k + 1) / 2) e}

/-- (S51): `E_k`, the edges `(d_k, b_k)_E`-clustered in `N_k`. -/
def eClusteredAt (d b : ℕ → ℝ) (N : Set W.G.edgeSet) (k : ℕ) : Set W.G.edgeSet :=
  {e | e ∈ W.eResid d b N k ∧ W.EClustered (W.eResid d b N k) (d k) (b k) e}

/-- (S52): `ℰ_k`, the edges `(d_k/2, b_k + d_k/2)_E`-isolated in `𝒩_k`. -/
def eIsolatedAt (d b : ℕ → ℝ) (N : Set W.G.edgeSet) (k : ℕ) : Set W.G.edgeSet :=
  {e | W.EIsolatedIn (W.eIsol d b N k) (d k / 2) (b k + d k / 2) e}

/-- A level-`k` error cluster `N_{k,i}` of the faulty-edge set `N` (p. 9, Definition S8,
Proposition S11): a nonempty `(d_k, b_k)_E`-cluster in `N_k`, `k ≥ 1`. -/
def IsErrCluster (d b : ℕ → ℝ) (N : Set W.G.edgeSet) (k : ℕ) (C : Set W.G.edgeSet) : Prop :=
  1 ≤ k ∧ C.Nonempty ∧ W.EIsCluster (W.eResid d b N k) (d k) (b k) C

/-- Lemma S13: `M_k(e)`, the inclusion-minimal edge sets `N` with `e ∈ 𝒩_k(N)`:
(1) `e ∈ 𝒩_k(N) ⊆ N` and (2) `e ∉ 𝒩_k(N')` for every `N' ⊊ N`. -/
def minimalConfigs (d b : ℕ → ℝ) (k : ℕ) (e : W.G.edgeSet) : Set (Set W.G.edgeSet) :=
  {N | e ∈ W.eIsol d b N k ∧ ∀ N', N' ⊂ N → e ∉ W.eIsol d b N' k}

/-- The locality condition `|B_e(r)| ≤ A(1 + Λr)^Δ` for every edge `e` and every integer
`r ≥ 0` (as printed in Lemma S15, (S95)). -/
def LocalityNat (A Λ Δ : ℝ) : Prop :=
  ∀ (e : W.G.edgeSet) (r : ℕ), ((W.eball e r).ncard : ℝ) ≤ A * (1 + Λ * r) ^ Δ

/-- The locality condition `|B_e(r)| ≤ A(1 + Λr)^Δ` for every edge `e` and every real
`r ≥ 0` ((12), (S74), and the form supplied by Lemma S14). -/
def LocalityReal (A Λ Δ : ℝ) : Prop :=
  ∀ (e : W.G.edgeSet) (r : ℝ), 0 ≤ r → ((W.eball e r).ncard : ℝ) ≤ A * (1 + Λ * r) ^ Δ

/-! ### Faulty edges, detection events, associated processing clusters -/

/-- The detection events induced by a faulty-edge set `N` (p. 3, (S1)): the non-boundary
vertices incident to an odd number of edges of `N`. -/
def syndrome (N : Set W.G.edgeSet) : Set V :=
  {v | v ∉ W.bd ∧ Odd {e : W.G.edgeSet | e ∈ N ∧ v ∈ (e : Sym2 V)}.ncard}

/-- The minimum-weight embedded matching (MWEM) problem (p. 3): `M ⊆ E` is an MWEM for the
active detectors `D` if every non-boundary vertex has odd degree in `M` exactly when it lies in `D`
(boundary vertices may have any degree), i.e. `syndrome M = D`, and no edge set with the same
property has smaller total weight. -/
def IsMWEM (D : Set V) (M : Set W.G.edgeSet) : Prop :=
  W.syndrome M = D ∧
    ∀ M' : Set W.G.edgeSet, W.syndrome M' = D → ∑ᶠ e ∈ M, W.w e ≤ ∑ᶠ e ∈ M', W.w e

/-- The endpoints `⋃_{e ∈ C} ∂e` of a set of edges. -/
def endpts (C : Set W.G.edgeSet) : Set V := {v | ∃ e ∈ C, v ∈ (e : Sym2 V)}

/-- Definition S28, (S150): the processing cluster associated with an edge set
`P(C) = (D ∪ V_bd) ∩ ⋃_{e ∈ C} ∂e`. -/
def assocP (D : Set V) (C : Set W.G.edgeSet) : Set V := (D ∪ W.bd) ∩ W.endpts C

/-- (S151): `D̂_k = (D ∪ V_bd) ∩ ⋃_{e ∈ N_k} ∂e`. -/
def hatD (d b : ℕ → ℝ) (D : Set V) (N : Set W.G.edgeSet) (k : ℕ) : Set V :=
  (D ∪ W.bd) ∩ W.endpts (W.eResid d b N k)

/-- The induced faulty-edge model (S2): a distribution `μ` of the faulty-edge set `N ⊆ E` with
`Pr[N ⊇ S] ≤ p̃^{|S|}` for every set `S` of edges. -/
def HasEdgeRate (μ : PMF (Set W.G.edgeSet)) (pt : ℝ) : Prop :=
  ∀ S : Set W.G.edgeSet, μ.toOuterMeasure {N | S ⊆ N} ≤ ENNReal.ofReal (pt ^ S.ncard)

end WGraph

/-- Standing hypotheses (S37)/(S47) on the scale sequences: for levels `k ≥ 1`, `d_k` and `b_k`
are monotonically increasing and `b_k ≥ d_k > 0`. -/
def ScaleSeq (d b : ℕ → ℝ) : Prop :=
  (∀ k, 1 ≤ k → d k ≤ d (k + 1) ∧ b k ≤ b (k + 1)) ∧ ∀ k, 1 ≤ k → 0 < d k ∧ d k ≤ b k

/-- The level-`k` product of (S75)/(S98):
`∏_{j=0}^{k-2} [A(1 + Λ(b_{k-j-1} + d_{k-j-1}/2))^Δ]^{2^j}` (empty product `1` at `k = 1`). -/
noncomputable def clusterProd (A Λ Δ : ℝ) (d b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (k - 1), (A * (1 + Λ * (b (k - j - 1) + d (k - j - 1) / 2)) ^ Δ) ^ (2 ^ j)

end ParSparseBlossom


