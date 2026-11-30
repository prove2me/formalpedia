-- Prove2me | Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs
-- name    : RobertsonSeymour1986_GM5_ExGrid_Defs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:11.176156+00:00
-- url     : https://prove2.me/theorems/daaf0e2f-e239-5e57-943a-349634624a92
-- title:
--   Paths, linkages, grills and parameters for the excluded grid theorem
-- statement:
--   Vocabulary for the excluded-grid argument of Diestel, Jensen, Gorbunov and Thomassen, used to prove Robertson–Seymour (7.3).
--
--   1. **Paths as vertex lists.** A list $p=(v_0,\dots,v_\ell)$ is a *path* of $G$ (`IsPathL`) if it is nonempty, has no repeated vertex and $v_{i}v_{i+1}\in E(G)$ for all $i$. Its *inner vertices* (`inner`) are $v_1,\dots,v_{\ell-1}$.
--
--   2. **$C$-paths and linkages.** For vertex sets $C,S,T$, an *$S$–$T$ path through $C$* (`IsCPath`) is a path with $v_0\in S$, $v_\ell\in T$ and all inner vertices in $C$. A *linkage* (`IsLinkage`) is a list of pairwise vertex-disjoint such paths.
--
--   3. **Union graphs.** `edgesL L` is the set of edges $v_iv_{i+1}$ traversed by the lists in $L$, and `pathsGraph L` is the graph with exactly these edges.
--
--   4. **Linked sets.** $X$ is *$k$-linked through $C$* (`XLinked`) if for all $Y,Z\subseteq X$ with $|Y|=|Z|\le k$ there are $|Y|$ disjoint $Y$–$Z$ paths whose inner vertices lie in $C$ (the "externally $k$-connected" sets of DJGT, Section 1).
--
--   5. **Neighbourhood.** $N(C)$ (`nbhd`) is the set of vertices outside $C$ with a neighbour in $C$.
--
--   6. **Grills.** A graph $\Gamma$ on $\{0,\dots,N-1\}\times\{0,\dots,D-1\}$ is an *$(N,D)$-grill* (`IsGrill`) if $(s,n)$ is adjacent to $(s,n+1)$ for every row $s$ and every column $\{(s,n): s<N\}$ induces a connected subgraph (cf. Leaf–Seymour, Section 2).
--
--   7. **Parameters.** $N_r=r^r+1$, $D_r=r^2N_r^{\,r}$, $c_r=4(N_r+1)$,
--   $$K(r,M)=\bigl(2M D_r^2 c_r+1\bigr)^M,\qquad K_{\mathrm{big}}(r)=(r^2+1)\,K(r,r^4).$$
--
--   These objects are used to show that a graph with a haven of order $K_{\mathrm{big}}(r)$ has an $r\times r$ grid minor, which yields (7.3) with the paper's constant $\theta_9$.
-- source:
--   Diestel, Jensen, Gorbunov, Thomassen, Highly connected sets and the excluded grid theorem, J. Combin. Theory Ser. B 75 (1999) 61-73, Sections 1 and 3; Leaf-Seymour, Tree-width and planar minors, JCTB 2015, Section 2 (grills)

import Mathlib

namespace RobertsonSeymour1986.GM5.ExGrid

/-- `p` (a list of vertices) is a path of `G`: nonempty, no repeated vertex, consecutive entries
adjacent. -/
def IsPathL {V : Type} (G : SimpleGraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ List.IsChain G.Adj p

/-- The inner vertices of a vertex list: all entries except the first and the last. -/
def inner {V : Type} (p : List V) : List V := p.tail.dropLast

/-- `p` is an `S`–`T` path of `G` all of whose inner vertices lie in `C`: a path whose first vertex
is in `S`, whose last vertex is in `T`, and whose other vertices are in `C`. -/
def IsCPath {V : Type} (G : SimpleGraph V) (C S T : Finset V) (p : List V) : Prop :=
  IsPathL G p ∧ (∃ a, p.head? = some a ∧ a ∈ S) ∧ (∃ b, p.getLast? = some b ∧ b ∈ T) ∧
    ∀ v ∈ inner p, v ∈ C

/-- A linkage: a list of pairwise vertex-disjoint `S`–`T` paths of `G` with inner vertices in
`C`. -/
def IsLinkage {V : Type} (G : SimpleGraph V) (C S T : Finset V) (L : List (List V)) : Prop :=
  (∀ p ∈ L, IsCPath G C S T p) ∧ L.Pairwise (fun p q => ∀ v ∈ p, v ∉ q)

/-- The edges traversed by the vertex lists in `L` (pairs of consecutive entries). -/
def edgesL {V : Type} (L : List (List V)) : Set (Sym2 V) :=
  {e | ∃ p ∈ L, e ∈ (p.zip p.tail).map (fun xy => s(xy.1, xy.2))}

/-- The graph formed by the union of the vertex lists in `L`. -/
def pathsGraph {V : Type} (L : List (List V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (edgesL L)

/-- `X ⊆ V(G)` is `k`-linked through `C`: for all `Y, Z ⊆ X` with `|Y| = |Z| ≤ k` there are `|Y|`
disjoint `Y`–`Z` paths whose inner vertices lie in `C`. -/
def XLinked {V : Type} (G : SimpleGraph V) (C X : Finset V) (k : ℕ) : Prop :=
  ∀ Y Z : Finset V, Y ⊆ X → Z ⊆ X → Y.card = Z.card → Y.card ≤ k →
    ∃ L : List (List V), L.length = Y.card ∧ IsLinkage G C Y Z L

/-- The neighbourhood `N(C)` of a vertex set: vertices outside `C` adjacent to a vertex of `C`. -/
noncomputable def nbhd {V : Type} [Fintype V] (G : SimpleGraph V) (C : Finset V) : Finset V := by
  classical exact Finset.univ.filter (fun x => x ∉ C ∧ ∃ y ∈ C, G.Adj x y)

/-- An `(N, D)`-grill: a graph on `Fin N × Fin D` in which every row `s` contains the path
`(s,0)-(s,1)-…-(s,D-1)` and every column `{(s, n) : s}` induces a connected subgraph. -/
def IsGrill {N D : ℕ} (Γ : SimpleGraph (Fin N × Fin D)) : Prop :=
  (∀ (s : Fin N) (n n' : Fin D), n.val + 1 = n'.val → Γ.Adj (s, n) (s, n')) ∧
    ∀ n : Fin D, (Γ.comap (fun s : Fin N => (s, n))).Connected

/-- Number of rows used by the grill lemma for an `r × r` grid. -/
def Nrows (r : ℕ) : ℕ := r ^ r + 1

/-- Number of columns used by the grill lemma for an `r × r` grid. -/
def Dcols (r : ℕ) : ℕ := r ^ 2 * Nrows r ^ r

/-- The shrinking factor of one linkage step. -/
def cfac (r : ℕ) : ℕ := 4 * (Nrows r + 1)

/-- The size of the path families needed to route `M` demands disjointly. -/
def Kdem (r M : ℕ) : ℕ := (2 * M * Dcols r ^ 2 * cfac r + 1) ^ M

/-- The haven order that forces an `r × r` grid minor. -/
def Kbig (r : ℕ) : ℕ := (r * r + 1) * Kdem r (r * r * (r * r))

end RobertsonSeymour1986.GM5.ExGrid


