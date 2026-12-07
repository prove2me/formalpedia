-- Prove2me | Definitions.hex_a3.hex_67.Def_SimplifiedQWR_Complexes
-- name    : SimplifiedQWR_Complexes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:44.588651+00:00
-- url     : https://prove2.me/theorems/a367735d-dfaa-529e-8741-8c65c1e2e822
-- title:
--   Simplicial and polygonal complexes, realizations, combs $S^r_{L,n}$, product complexes, Cheeger constant
-- statement:
--   This module fixes the combinatorial topology used by the mission.
--
--   1. A **finite simplicial complex** is a family of nonempty vertex sets closed under nonempty subsets and containing every singleton. Its **geometric realization** is the set of points $t\in\mathbb R^V$ with $t\ge0$, $\sum_v t_v=1$ and support contained in a simplex, with the topology of $\mathbb R^V$. Its size $|X|$ is the number of simplices, $X(i)$ the set of $i$-simplices, the degree of a vertex the number of simplices containing it, $|X_{\ge v}(2)|$ the number of triangles containing $v$.
--   2. A **polygonal 2-complex** $Y$ has vertices, a set of edges (pairs of distinct vertices) and faces, each attached along a simple closed edge cycle with at least three vertices. Its realization cones every face to an apex over its boundary cycle. Incidence counts: edges per vertex, faces per edge, edges per face; $|Y|$ is the total number of cells.
--   3. **Cone condition** (p. 14): a graph $G$ is embedded in $Y$ as a subcomplex (injectively on vertices, edges to edges) and $Y$ is contractible. For a CW pair this is equivalent to $(Y,G)$ being homotopy equivalent to $(\operatorname{cone}G,G)$ relative to $G$.
--   4. The **relaxed comb** $S^r_{L,n}$ (Definition 4.8): a path on $L$ vertices $0,\dots,L-1$ and $n$ teeth, tooth $i$ attached to path vertex $\lfloor iL/n\rfloor$. The comb $\mathcal S_n$ of Figure 13 is $S^r_{n,n}$.
--   5. The **product cell complex** $G\times H$ of two graphs: vertices $V(G)\times V(H)$, edges $e\times\{b\}$ and $\{a\}\times f$, and a square face $e\times f$ for every pair of edges.
--   6. A graph has **Cheeger constant at least $h$** (eq. (20)) if $|\partial S|\ge h\min\{|S|,|V\setminus S|\}$ for every vertex set $S$, $\partial S$ the set of edges leaving $S$.
--   7. A **geometrically local embedding** of a simplicial complex in $[0,N]^{t+1}$ with constant $L$: an injective vertex placement in the box with every edge of length at most $L$ and at most $L$ vertices in every closed unit ball.
--
--   **Formalization Note** Graphs are simple graphs; cell complexes are regular polygonal complexes with a simple 1-skeleton. "Geometrically local" is not defined in the paper; item 7 is the standard Bravyi–Poulin–Terhal reading.
-- source:
--   Hsieh, Li, Lin, Simplified Quantum Weight Reduction with Optimal Bounds, arXiv:2510.09601v2, cone p. 11; cell complexes and the cone condition pp. 14-15; simplicial complexes pp. 21, 23; Figure 13 p. 22; Definition 4.8 p. 31; product p. 27; eq. (20) p. 36

import Mathlib

/-!
Finite simplicial complexes, polygonal 2-dimensional cell complexes, their geometric
realizations, incidence counts, combs and relaxed combs, product cell complexes of graphs,
the Cheeger constant of a graph, and geometric locality of a simplicial complex
(Hsieh, Li, Lin, arXiv:2510.09601v2: cone p. 11; cell complexes and the cone condition
pp. 14–15; simplicial complexes, `X(i)`, `|X_{⩾v}(2)|`, degree pp. 21, 23; combs `𝒮_n`
(Figure 13) p. 22; relaxed combs `S^r_{w,n}` Definition 4.8 p. 31; product `𝒳^q` p. 27;
Cheeger constant eq. (20) p. 36).

Geometric realizations are the standard ones: for a finite family of vertex sets `S`, the
realization is the set of points `t : V → ℝ` with `t ≥ 0`, `∑ t = 1`, and support contained in
some member of `S`, with the topology of `ℝ^V`. A polygonal 2-complex is realized by coning each
polygonal face to an apex (a polygon is the cone on its boundary circle).
-/

namespace SimplifiedQWR

open scoped Classical

/-- The geometric realization of a finite family `S` of vertex sets on a finite vertex type `V`:
convex combinations `t` of vertices whose support lies inside a member of `S`
(a subspace of `ℝ^V`). -/
def geomReal {V : Type*} [Fintype V] (S : Finset (Finset V)) : Set (V → ℝ) :=
  {t | (∀ v, 0 ≤ t v) ∧ ∑ v, t v = 1 ∧ ∃ σ ∈ S, ∀ v, t v ≠ 0 → v ∈ σ}

/-- A finite abstract simplicial complex: a finite vertex type, every vertex `{v}` is a simplex,
simplices are nonempty and closed under taking nonempty subsets. -/
structure SComplex : Type 1 where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  faces : Finset (Finset V)
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  down_closed : ∀ s ∈ faces, ∀ t : Finset V, t ⊆ s → t.Nonempty → t ∈ faces
  vertex_mem : ∀ v : V, ({v} : Finset V) ∈ faces

attribute [instance] SComplex.fintypeV SComplex.decEqV

namespace SComplex

variable (K : SComplex)

/-- The geometric realization `|K|`. -/
def Realization : Type := geomReal K.faces

instance : TopologicalSpace K.Realization := by unfold Realization; infer_instance

/-- `|K|`: the number of simplices (cells) of `K`. -/
def size : ℕ := K.faces.card

/-- `K(i)`: the `i`-dimensional simplices (vertex sets of cardinality `i + 1`). -/
def cells (i : ℕ) : Finset (Finset K.V) := K.faces.filter (fun s => s.card = i + 1)

/-- `K` has dimension at most `t`: every simplex has at most `t + 1` vertices. -/
def DimLE (t : ℕ) : Prop := ∀ s ∈ K.faces, s.card ≤ t + 1

/-- The degree of a vertex `v`: the number of simplices containing `v`. -/
def vdeg (v : K.V) : ℕ := (K.faces.filter (fun s => v ∈ s)).card

/-- `|K_{⩾v}(2)|`: the number of triangles (2-simplices) containing the vertex `v`. -/
def triDeg (v : K.V) : ℕ := (K.faces.filter (fun s => s.card = 3 ∧ v ∈ s)).card

/-- The number of vertices adjacent to `v` (vertices `u ≠ v` with `{u, v}` a simplex). -/
def nbrCount (v : K.V) : ℕ := (Finset.univ.filter (fun u => u ≠ v ∧ ({u, v} : Finset K.V) ∈ K.faces)).card

/-- Reading of "a geometrically local embedding in `ℝ^{t+1}` within `[0, N]^{t+1}`" (p. 23)
with locality constant `L`: an injective placement of the vertices in the box `[0, N]^{t+1}` such
that the endpoints of every edge are at distance at most `L` and every closed ball of radius `1`
contains at most `L` vertices. -/
def GeomLocal (t : ℕ) (N L : ℝ) : Prop :=
  ∃ p : K.V → EuclideanSpace ℝ (Fin (t + 1)),
    Function.Injective p ∧
    (∀ v i, 0 ≤ p v i ∧ p v i ≤ N) ∧
    (∀ u v, u ≠ v → ({u, v} : Finset K.V) ∈ K.faces → dist (p u) (p v) ≤ L) ∧
    (∀ y : EuclideanSpace ℝ (Fin (t + 1)),
      ((Finset.univ.filter (fun v => dist (p v) y ≤ 1)).card : ℝ) ≤ L)

end SComplex

/-- The edges `{l₀,l₁}, {l₁,l₂}, …, {l_{m-1},l₀}` of the closed cycle with vertex list `l`. -/
def cycleEdges {V : Type*} [DecidableEq V] (l : List V) : Finset (Sym2 V) :=
  ((l.zip (l.rotate 1)).map (fun p => s(p.1, p.2))).toFinset

/-- A finite 2-dimensional polygonal cell complex: vertices `V`, a finite set `E` of edges
(unordered pairs of distinct vertices), and faces `F`, each a polygon attached along a simple
closed edge cycle `bd f` (at least three distinct vertices, consecutive vertices joined by edges
of `E`). Distinct faces may share their boundary cycle. -/
structure PolyComplex : Type 1 where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  E : Finset (Sym2 V)
  F : Type
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  bd : F → List V
  edge_not_diag : ∀ e ∈ E, ¬ e.IsDiag
  bd_nodup : ∀ f, (bd f).Nodup
  bd_length : ∀ f, 3 ≤ (bd f).length
  bd_edges : ∀ f, cycleEdges (bd f) ⊆ E

attribute [instance] PolyComplex.fintypeV PolyComplex.decEqV PolyComplex.fintypeF
  PolyComplex.decEqF

namespace PolyComplex

variable (Y : PolyComplex)

/-- The edges of the face `f`. -/
def faceEdges (f : Y.F) : Finset (Sym2 Y.V) := cycleEdges (Y.bd f)

/-- `|Y|`: the number of cells (vertices, edges and faces). -/
def size : ℕ := Fintype.card Y.V + Y.E.card + Fintype.card Y.F

/-- The number of edges incident to the vertex `v`. -/
def vertexDeg (v : Y.V) : ℕ := (Y.E.filter (fun e => v ∈ e)).card

/-- The number of faces incident to the edge `e`. -/
def edgeFaceDeg (e : Sym2 Y.V) : ℕ := (Finset.univ.filter (fun f => e ∈ Y.faceEdges f)).card

/-- The number of edges of the face `f`. -/
def faceSize (f : Y.F) : ℕ := (Y.faceEdges f).card

/-- The simplices generating the realization: each vertex, each edge, and for each face `f` with
apex `f` the triangles `{f, u, v}` over the edges `{u, v}` of `f`. -/
def realGens : Finset (Finset (Y.V ⊕ Y.F)) :=
  (Finset.univ.image (fun v : Y.V => ({Sum.inl v} : Finset (Y.V ⊕ Y.F)))) ∪
  (Y.E.image (fun e => e.toFinset.map Function.Embedding.inl)) ∪
  (Finset.univ.biUnion (fun f : Y.F =>
    (Y.faceEdges f).image (fun e => insert (Sum.inr f) (e.toFinset.map Function.Embedding.inl))))

/-- The geometric realization of the polygonal complex (each polygon realized as the cone on its
boundary cycle). -/
def Realization : Type := geomReal Y.realGens

instance : TopologicalSpace Y.Realization := by unfold Realization; infer_instance

/-- `j : V(G) → V(Y)` embeds the graph `G` into `Y` as a subcomplex: `j` is injective and sends
every edge of `G` to an edge of `Y`. -/
def EmbedsGraph {B : Type*} (G : SimpleGraph B) (j : B → Y.V) : Prop :=
  Function.Injective j ∧ ∀ u v, G.Adj u v → s(j u, j v) ∈ Y.E

/-- The pair `(Y, G)` is homotopy equivalent to `(cone G, G)` (p. 14): `G` is embedded in `Y` as a
subcomplex and `Y` is contractible. For a CW pair `(Y, G)` this is equivalent to a homotopy
equivalence `Y ≃ cone(G)` relative to `G` (`cone G` is contractible and the inclusion of a
subcomplex is a cofibration). -/
def IsConeOver {B : Type*} (G : SimpleGraph B) (j : B → Y.V) : Prop :=
  Y.EmbedsGraph G j ∧ ContractibleSpace Y.Realization

end PolyComplex

/-- The relaxed comb `S^r_{L,n}` (Definition 4.8, p. 31): a line (backbone) of `L` vertices
`0, …, L-1` and `n` teeth; tooth `i` (for `i = 0, …, n-1`) is attached to backbone vertex
`⌊i·L/n⌋`. The comb `𝒮_n` of Figure 13 (p. 22, `2n` vertices) is `S^r_{n,n}`. Vertices:
`Sum.inl` = backbone, `Sum.inr` = teeth. -/
def relaxedComb (L n : ℕ) : SimpleGraph (Fin L ⊕ Fin n) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val
    | Sum.inl i, Sum.inr t => i.val = t.val * L / n
    | _, _ => False

/-- The edges of the product cell complex `G × H`: `e × {b}` for edges `e` of `G` and vertices
`b` of `H`, and `{a} × f` for vertices `a` of `G` and edges `f` of `H`. -/
noncomputable def prodEdges {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (G : SimpleGraph A) (H : SimpleGraph B) : Finset (Sym2 (A × B)) :=
  (G.edgeFinset ×ˢ (Finset.univ : Finset B)).image
      (fun p => Sym2.map (fun a => (a, p.2)) p.1) ∪
    ((Finset.univ : Finset A) ×ˢ H.edgeFinset).image
      (fun p => Sym2.map (fun b => (p.1, b)) p.2)

/-- The boundary square `(a₁,b₁), (a₂,b₁), (a₂,b₂), (a₁,b₂)` of the face `e × f`, where
`e = {a₁, a₂}` and `f = {b₁, b₂}`. -/
noncomputable def prodSquare {A B : Type} (e : Sym2 A) (f : Sym2 B) : List (A × B) :=
  let a := (Quot.out e : A × A)
  let b := (Quot.out f : B × B)
  [(a.1, b.1), (a.2, b.1), (a.2, b.2), (a.1, b.2)]

/-- The product cell complex `G × H` of two simple graphs (p. 27, `𝒳^q = 𝒮_{n_x} × 𝒮_{n_z}`):
vertices `V(G) × V(H)`, edges `e × {b}` and `{a} × f`, and one square face `e × f` for every
pair of edges. -/
noncomputable def prodComplex {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (G : SimpleGraph A) (H : SimpleGraph B) : PolyComplex where
  V := A × B
  E := prodEdges G H
  F := {e // e ∈ G.edgeFinset} × {f // f ∈ H.edgeFinset}
  bd ef := prodSquare ef.1.1 ef.2.1
  edge_not_diag := by
    classical
    intro e he
    simp only [prodEdges, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, true_and] at he
    rcases he with ⟨⟨e', b⟩, he', rfl⟩ | ⟨⟨a, f'⟩, hf', rfl⟩
    · intro hd
      rw [Sym2.isDiag_map (fun x y h => by simpa using congrArg Prod.fst h)] at hd
      exact (SimpleGraph.not_isDiag_of_mem_edgeFinset he') hd
    · intro hd
      rw [Sym2.isDiag_map (fun x y h => by simpa using congrArg Prod.snd h)] at hd
      exact (SimpleGraph.not_isDiag_of_mem_edgeFinset hf') hd
  bd_nodup := by
    classical
    rintro ⟨⟨e, he⟩, ⟨f, hf⟩⟩
    have hne : (Quot.out e : A × A).1 ≠ (Quot.out e).2 := by
      intro h
      apply SimpleGraph.not_isDiag_of_mem_edgeFinset he
      rw [← Quot.out_eq e]
      exact h
    have hnf : (Quot.out f : B × B).1 ≠ (Quot.out f).2 := by
      intro h
      apply SimpleGraph.not_isDiag_of_mem_edgeFinset hf
      rw [← Quot.out_eq f]
      exact h
    simp [prodSquare, hne, hnf, hne.symm, hnf.symm]
  bd_length := by intro _; simp [prodSquare]
  bd_edges := by
    classical
    rintro ⟨⟨e, he⟩, ⟨f, hf⟩⟩
    have he' : s((Quot.out e : A × A).1, (Quot.out e).2) = e := Quot.out_eq e
    have hf' : s((Quot.out f : B × B).1, (Quot.out f).2) = f := Quot.out_eq f
    have h1 : s(((Quot.out e : A × A).1, (Quot.out f : B × B).1),
        ((Quot.out e : A × A).2, (Quot.out f : B × B).1)) ∈ prodEdges G H :=
      Finset.mem_union_left _ (Finset.mem_image.2
        ⟨(s((Quot.out e : A × A).1, (Quot.out e).2), (Quot.out f : B × B).1), by simp [he', he], rfl⟩)
    have h2 : s(((Quot.out e : A × A).2, (Quot.out f : B × B).1),
        ((Quot.out e : A × A).2, (Quot.out f : B × B).2)) ∈ prodEdges G H :=
      Finset.mem_union_right _ (Finset.mem_image.2
        ⟨((Quot.out e : A × A).2, s((Quot.out f : B × B).1, (Quot.out f).2)), by simp [hf', hf], rfl⟩)
    have h3 : s(((Quot.out e : A × A).2, (Quot.out f : B × B).2),
        ((Quot.out e : A × A).1, (Quot.out f : B × B).2)) ∈ prodEdges G H := by
      rw [Sym2.eq_swap]
      exact Finset.mem_union_left _ (Finset.mem_image.2
        ⟨(s((Quot.out e : A × A).1, (Quot.out e).2), (Quot.out f : B × B).2), by simp [he', he], rfl⟩)
    have h4 : s(((Quot.out e : A × A).1, (Quot.out f : B × B).2),
        ((Quot.out e : A × A).1, (Quot.out f : B × B).1)) ∈ prodEdges G H := by
      rw [Sym2.eq_swap]
      exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨((Quot.out e : A × A).1, s((Quot.out f : B × B).1, (Quot.out f).2)), by simp [hf', hf], rfl⟩)
    intro x hx
    simp only [cycleEdges, prodSquare, List.mem_toFinset] at hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- The edge boundary `∂S` of a vertex set `S` in a graph: the edges with exactly one endpoint
in `S`. -/
noncomputable def edgeBoundary {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∉ S, e = s(u, v))

/-- The graph `G` has Cheeger constant at least `h` (eq. (20), p. 36): for every vertex set
`S`, `|∂S| ⩾ h · min{|S|, |V ∖ S|}`. -/
def HasCheegerAtLeast {V : Type*} [Fintype V] (G : SimpleGraph V) (h : ℝ) : Prop :=
  ∀ S : Finset V, h * (min S.card Sᶜ.card : ℕ) ≤ ((edgeBoundary G S).card : ℝ)

/-- Maximum degree at most `D`. -/
def MaxDegLE {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ v, (G.neighborFinset v).card ≤ D

end SimplifiedQWR


