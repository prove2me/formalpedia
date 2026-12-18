-- Prove2me | Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
-- name    : TuzaBelowEightThirds_TuzaCore_part1
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T10:55:19.43865+00:00
-- url     : https://prove2.me/theorems/1b22eebf-b400-5004-89f7-99aab5b89e61
-- title:
--   Triangle Packings, Edge Covers, Extremal Invariants, and Cluster Subgraphs on Simple Graphs
-- statement:
--   This module establishes the foundational graph-theoretic objects of the end-to-end formalization directly on Mathlib's `SimpleGraph V` over a vertex type $V$ with decidable equality. For a vertex finset $T$, `triEdges T` forms its finset of unordered non-diagonal edges in `Sym2 V`, and `packEdges P` takes the edge union over a triangle family $P$. The predicates `IsTriangle G T` (defined as `G.IsNClique 3 T`), `triFinset G`, and `IsTrianglePacking G P` (a family of pairwise edge-disjoint triangles in $G$) are equipped with structural lemmas covering $3$-vertex decomposition (`tri_destruct`, `card_triEdges_of_card_three`), triangle uniqueness from two shared edges (`eq_of_two_edges_in_tri`, `triEdges_inj`), unique edge ownership within a packing (`exists_unique_owner_of_mem_packEdges`), edge-count additivity (`card_packEdges_of_packing`), insertion, union, erasure, and characterization of triangles and packings under edge deletion (`isNClique_deleteEdges_iff`, `isTrianglePacking_deleteEdges_iff`).
--
--   Triangle covers are formalized by `IsTriangleCover G E` (every triangle of $G$ shares at least one edge with $E$) and linked via `isTriangleCover_iff_cliqueFree_deleteEdges` to `CanBeMadeTriangleFree G m` (existence of at most $m$ edges whose deletion leaves $G$ $3$-clique-free). When $V$ is finite and adjacency is decidable, `packingsFinset G` and `coversFinset G` enumerate all triangle packings and edge-subset covers, defining the exact extremal invariants $\nu(G)$ (`nu G`, maximum packing cardinality) and $\tau(G)$ (`tau G`, minimum cover cardinality), accompanied by optimality and witness-existence lemmas (`card_le_nu`, `exists_max_packing`, `tau_le_card`, `exists_min_cover_subset`, `canBeMadeTriangleFree_of_tau_le`).
--
--   The final section defines the triangle cluster decomposition used to strengthen global ratio bounds by an additive component term. The triangle edge-intersection graph `triInterGraph G` has the triangles of $G$ as vertices, with two distinct triangles adjacent precisely when they share an edge. Its number of connected components defines $c_\Delta(G)$ (`cDelta G`), and for each connected component $C$, the definitions `compTris G C`, `compEdges G C`, and `compGraph G C` extract the triangles, edge support, and spanning cluster subgraph of $C$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Sections 1, 2, and 7 / TuzaCore.lean

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TrianglesAndPackings

variable {V : Type*} [DecidableEq V]

/-- The finset of unordered edges of a vertex set `T` (as non-diagonal `Sym2 V` pairs). -/
def triEdges (T : Finset V) : Finset (Sym2 V) :=
  T.offDiag.image (fun p => s(p.1, p.2))

@[simp]
theorem mem_triEdges_iff {T : Finset V} {e : Sym2 V} :
    e ∈ triEdges T ↔ ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ s(u, v) = e := by
  simp only [triEdges, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, hEq⟩
    exact ⟨a, ha, b, hb, hab, hEq⟩
  · rintro ⟨u, hu, v, hv, huv, hEq⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, hEq⟩

@[simp]
theorem mem_triEdges_mk_iff {T : Finset V} {u v : V} :
    s(u, v) ∈ triEdges T ↔ u ∈ T ∧ v ∈ T ∧ u ≠ v := by
  rw [mem_triEdges_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab, hEq⟩
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, hu, v, hv, huv, rfl⟩

theorem not_isDiag_of_mem_triEdges {T : Finset V} {e : Sym2 V} (he : e ∈ triEdges T) :
    ¬ e.IsDiag := by
  obtain ⟨u, _, v, _, huv, rfl⟩ := mem_triEdges_iff.mp he
  simpa [Sym2.mk_isDiag_iff] using huv

theorem triEdges_mono {T₁ T₂ : Finset V} (h : T₁ ⊆ T₂) : triEdges T₁ ⊆ triEdges T₂ := by
  intro e he
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_triEdges_iff.mp he
  exact mem_triEdges_mk_iff.mpr ⟨h hu, h hv, huv⟩

theorem triEdges_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triEdges ({a, b, c} : Finset V) = {s(a, b), s(a, c), s(b, c)} := by
  ext e
  refine Sym2.ind (fun u v => ?_) e
  simp only [mem_triEdges_mk_iff, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  constructor
  · rintro ⟨hu, hv, huv⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · exact (huv rfl).elim
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact (huv rfl).elim
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl, hab.symm⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl), hac⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl, hac.symm⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hbc.symm⟩

theorem tri_destruct {T : Finset V} (hT : T.card = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      T = {a, b, c} ∧ triEdges T = {s(a, b), s(a, c), s(b, c)} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
  exact ⟨a, b, c, hab, hac, hbc, rfl, triEdges_triple hab hac hbc⟩

theorem card_triEdges_of_card_three {T : Finset V} (hT : T.card = 3) :
    (triEdges T).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, _, hE⟩ := tri_destruct hT
  rw [hE]
  have h12 : s(a, b) ≠ s(a, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hbc h2
    · exact hac h1
  have h13 : s(a, b) ≠ s(b, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  have h23 : s(a, c) ≠ s(b, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab h1
    · exact hbc h2.symm
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

theorem triEdges_nonempty_of_card_three {T : Finset V} (hT : T.card = 3) :
    (triEdges T).Nonempty :=
  Finset.card_pos.mp (by rw [card_triEdges_of_card_three hT]; omega)

theorem tri_destruct_of_mem_triEdges {T : Finset V} {u v : V}
    (hT : T.card = 3) (he : s(u, v) ∈ triEdges T) :
    ∃ w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      T = {u, v, w} ∧ triEdges T = {s(u, v), s(u, w), s(v, w)} := by
  obtain ⟨hu, hv, huv⟩ := mem_triEdges_mk_iff.mp he
  have hsub : ({u, v} : Finset V) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard_sdiff : (T \ {u, v}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hT, Finset.card_pair huv]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hw_mem : w ∈ T \ {u, v} := hw_eq ▸ Finset.mem_singleton_self w
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
  rcases hw_mem with ⟨hwT, hwu, hwv⟩
  have huw : u ≠ w := Ne.symm hwu
  have hvw : v ≠ w := Ne.symm hwv
  have hTeq : T = {u, v, w} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_cases hxuv : x ∈ ({u, v} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv ⊢
        rcases hxuv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hx' : x ∈ T \ {u, v} := Finset.mem_sdiff.mpr ⟨hx, hxuv⟩
        rw [hw_eq, Finset.mem_singleton] at hx'
        subst hx'
        simp
    · rw [hT, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hvw]
      · simp [huv, huw]
  exact ⟨w, huv, huw, hvw, hTeq, hTeq ▸ triEdges_triple huv huw hvw⟩

theorem mem_of_mem_edge_of_mem_triEdges {T : Finset V} {e : Sym2 V} {x : V}
    (he : e ∈ triEdges T) (hx : x ∈ e) : x ∈ T := by
  obtain ⟨u, hu, v, hv, _, rfl⟩ := mem_triEdges_iff.mp he
  rw [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> assumption

theorem eq_of_two_edges_in_tri {T₁ T₂ : Finset V}
    (hT₁ : T₁.card = 3) (hT₂ : T₂.card = 3)
    {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂)
    (h11 : e₁ ∈ triEdges T₁) (h21 : e₂ ∈ triEdges T₁)
    (h12 : e₁ ∈ triEdges T₂) (h22 : e₂ ∈ triEdges T₂) :
    T₁ = T₂ := by
  obtain ⟨u, _, v, _, huv, rfl⟩ := mem_triEdges_iff.mp h11
  obtain ⟨w₁, _, huw₁, hvw₁, hT₁eq, hE₁eq⟩ := tri_destruct_of_mem_triEdges hT₁ h11
  obtain ⟨w₂, _, huw₂, hvw₂, hT₂eq, hE₂eq⟩ := tri_destruct_of_mem_triEdges hT₂ h12
  rw [hE₁eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h21
  rw [hE₂eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h22
  have h21' : e₂ = s(u, w₁) ∨ e₂ = s(v, w₁) := by
    rcases h21 with h | h | h
    · exact (hne h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  have h22' : e₂ = s(u, w₂) ∨ e₂ = s(v, w₂) := by
    rcases h22 with h | h | h
    · exact (hne h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  have hw : w₁ = w₂ := by
    rcases h21' with rfl | rfl <;> rcases h22' with h | h
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact (huw₂ h1).elim
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (huv h1).elim
      · exact (hvw₁ h2.symm).elim
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (huv h1.symm).elim
      · exact (huw₁ h2.symm).elim
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact (hvw₂ h1).elim
  rw [hT₁eq, hT₂eq, hw]

theorem card_inter_triEdges_le_one_of_ne {T₁ T₂ : Finset V}
    (hT₁ : T₁.card = 3) (hT₂ : T₂.card = 3) (hne : T₁ ≠ T₂) :
    (triEdges T₁ ∩ triEdges T₂).card ≤ 1 := by
  by_contra hgt
  have hge : 1 < (triEdges T₁ ∩ triEdges T₂).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hene⟩ := Finset.one_lt_card.mp hge
  rw [Finset.mem_inter] at he₁ he₂
  exact hne (eq_of_two_edges_in_tri hT₁ hT₂ hene he₁.1 he₂.1 he₁.2 he₂.2)

theorem triEdges_inj {T₁ T₂ : Finset V}
    (hT₁ : T₁.card = 3) (hT₂ : T₂.card = 3) (heq : triEdges T₁ = triEdges T₂) :
    T₁ = T₂ := by
  by_contra hne
  have hle := card_inter_triEdges_le_one_of_ne hT₁ hT₂ hne
  rw [heq, Finset.inter_self, card_triEdges_of_card_three hT₂] at hle
  omega

theorem triEdges_subset_edgeSet_of_isNClique {G : SimpleGraph V} {T : Finset V}
    (hT : G.IsNClique 3 T) : (triEdges T : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_triEdges_iff.mp (Finset.mem_coe.mp he)
  exact hT.isClique hu hv huv

theorem triEdges_subset_edgeFinset_of_isNClique {G : SimpleGraph V} [Fintype G.edgeSet]
    {T : Finset V} (hT : G.IsNClique 3 T) : triEdges T ⊆ G.edgeFinset := by
  intro e he
  exact SimpleGraph.mem_edgeFinset.mpr (triEdges_subset_edgeSet_of_isNClique hT he)

theorem tri_of_edges_mem {G : SimpleGraph V} {a b c : V}
    (hab : s(a, b) ∈ G.edgeSet) (hac : s(a, c) ∈ G.edgeSet) (hbc : s(b, c) ∈ G.edgeSet) :
    G.IsNClique 3 ({a, b, c} : Finset V) :=
  SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩

theorem isNClique_of_triEdges_subset_edgeSet {G : SimpleGraph V} {T : Finset V}
    (hcard : T.card = 3) (hsub : (triEdges T : Set (Sym2 V)) ⊆ G.edgeSet) :
    G.IsNClique 3 T := by
  refine ⟨fun u hu v hv huv => ?_, hcard⟩
  exact hsub (Finset.mem_coe.mpr (mem_triEdges_mk_iff.mpr ⟨hu, hv, huv⟩))

/-- The union of all edges of triangles in a family `P`. -/
def packEdges (P : Finset (Finset V)) : Finset (Sym2 V) :=
  P.biUnion triEdges

@[simp]
theorem mem_packEdges_iff {P : Finset (Finset V)} {e : Sym2 V} :
    e ∈ packEdges P ↔ ∃ T ∈ P, e ∈ triEdges T :=
  Finset.mem_biUnion

@[simp]
theorem packEdges_empty : packEdges (∅ : Finset (Finset V)) = ∅ := by
  simp [packEdges]

@[simp]
theorem packEdges_singleton (T : Finset V) : packEdges ({T} : Finset (Finset V)) = triEdges T := by
  simp [packEdges]

theorem packEdges_union (P₁ P₂ : Finset (Finset V)) :
    packEdges (P₁ ∪ P₂) = packEdges P₁ ∪ packEdges P₂ :=
  Finset.union_biUnion

theorem packEdges_insert (T : Finset V) (P : Finset (Finset V)) :
    packEdges (insert T P) = triEdges T ∪ packEdges P :=
  Finset.biUnion_insert

theorem packEdges_mono {P₁ P₂ : Finset (Finset V)} (h : P₁ ⊆ P₂) :
    packEdges P₁ ⊆ packEdges P₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left triEdges h

theorem notMem_of_disjoint_packEdges {P : Finset (Finset V)} {T : Finset V}
    (hT : T.card = 3) (hdisj : Disjoint (triEdges T) (packEdges P)) : T ∉ P := by
  intro hTP
  obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three hT
  exact Finset.disjoint_left.mp hdisj he (mem_packEdges_iff.mpr ⟨T, hTP, he⟩)

/-- Predicate for a 3-vertex triangle in `G`. -/
def IsTriangle (G : SimpleGraph V) (T : Finset V) : Prop :=
  G.IsNClique 3 T

instance instDecidablePredIsTriangle (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidablePred (IsTriangle G) :=
  fun T => inferInstanceAs (Decidable (G.IsNClique 3 T))

/-- The finset of all triangles in `G`. -/
def triFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Finset (Finset V) :=
  G.cliqueFinset 3

@[simp]
theorem mem_triFinset_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {T : Finset V} :
    T ∈ triFinset G ↔ G.IsNClique 3 T :=
  SimpleGraph.mem_cliqueFinset_iff

/-- A triangle packing in `G` is a family of pairwise edge-disjoint triangles of `G`. -/
def IsTrianglePacking (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, G.IsNClique 3 T) ∧
  (P : Set (Finset V)).Pairwise (fun T₁ T₂ => Disjoint (triEdges T₁) (triEdges T₂))

instance instDecidablePredIsTrianglePacking (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidablePred (IsTrianglePacking G) := fun P =>
  decidable_of_iff
    ((∀ T ∈ P, G.IsNClique 3 T) ∧
      ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (triEdges T₁) (triEdges T₂))
    (by simp [IsTrianglePacking, Set.Pairwise])

theorem isTrianglePacking_empty (G : SimpleGraph V) : IsTrianglePacking G ∅ :=
  ⟨fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩

theorem isTrianglePacking_singleton {G : SimpleGraph V} {T : Finset V} (hT : G.IsNClique 3 T) :
    IsTrianglePacking G {T} :=
  ⟨fun T' h => by rw [Finset.mem_singleton.mp h]; exact hT, by simp⟩

theorem IsTrianglePacking.subset {G : SimpleGraph V} {P₁ P₂ : Finset (Finset V)}
    (hP₂ : IsTrianglePacking G P₂) (hsub : P₁ ⊆ P₂) : IsTrianglePacking G P₁ :=
  ⟨fun T hT => hP₂.1 T (hsub hT), hP₂.2.mono (Finset.coe_subset.mpr hsub)⟩

theorem IsTrianglePacking.mono {G H : SimpleGraph V} {P : Finset (Finset V)}
    (hGH : G ≤ H) (hP : IsTrianglePacking G P) : IsTrianglePacking H P :=
  ⟨fun T hT => (hP.1 T hT).mono hGH, hP.2⟩

theorem IsTrianglePacking.packEdges_subset_edgeSet {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : IsTrianglePacking G P) : (packEdges P : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨T, hTP, heT⟩ := mem_packEdges_iff.mp (Finset.mem_coe.mp he)
  exact triEdges_subset_edgeSet_of_isNClique (hP.1 T hTP) heT

theorem IsTrianglePacking.packEdges_subset_edgeFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    {P : Finset (Finset V)} (hP : IsTrianglePacking G P) : packEdges P ⊆ G.edgeFinset := by
  intro e he
  exact SimpleGraph.mem_edgeFinset.mpr (hP.packEdges_subset_edgeSet he)

theorem card_packEdges_of_packing {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : IsTrianglePacking G P) : (packEdges P).card = 3 * P.card := by
  have hpw : Set.PairwiseDisjoint (P : Set (Finset V)) triEdges := fun T₁ h1 T₂ h2 hne =>
    hP.2 h1 h2 hne
  rw [packEdges, Finset.card_biUnion hpw]
  have hsum : ∑ T ∈ P, (triEdges T).card = ∑ _T ∈ P, 3 :=
    Finset.sum_congr rfl (fun T hT => card_triEdges_of_card_three (hP.1 T hT).card_eq)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

theorem owner_eq_of_mem_triEdges {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : IsTrianglePacking G P) {T₁ T₂ : Finset V} {e : Sym2 V}
    (h1 : T₁ ∈ P) (h2 : T₂ ∈ P) (he1 : e ∈ triEdges T₁) (he2 : e ∈ triEdges T₂) :
    T₁ = T₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hP.2 h1 h2 hne) he1 he2

theorem exists_unique_owner_of_mem_packEdges {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : IsTrianglePacking G P) {e : Sym2 V} (he : e ∈ packEdges P) :
    ∃! T, T ∈ P ∧ e ∈ triEdges T := by
  obtain ⟨T, hTP, heT⟩ := mem_packEdges_iff.mp he
  exact ⟨T, ⟨hTP, heT⟩, fun T' ⟨hT'P, heT'⟩ => owner_eq_of_mem_triEdges hP hT'P hTP heT' heT⟩

theorem IsTrianglePacking.insert {G : SimpleGraph V} {P : Finset (Finset V)} {T : Finset V}
    (hP : IsTrianglePacking G P) (hT : G.IsNClique 3 T)
    (hdisj : Disjoint (triEdges T) (packEdges P)) :
    IsTrianglePacking G (insert T P) := by
  refine ⟨?_, ?_⟩
  · intro T' hT'
    rw [Finset.mem_insert] at hT'
    rcases hT' with rfl | hT'P
    · exact hT
    · exact hP.1 T' hT'P
  · intro T₁ h1 T₂ h2 hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h1 h2
    rcases h1 with rfl | h1P <;> rcases h2 with rfl | h2P
    · exact (hne rfl).elim
    · exact Finset.disjoint_left.mpr fun e he1 he2 =>
        Finset.disjoint_left.mp hdisj he1 (mem_packEdges_iff.mpr ⟨T₂, h2P, he2⟩)
    · exact (Finset.disjoint_left.mpr fun e he2 he1 =>
        Finset.disjoint_left.mp hdisj he2 (mem_packEdges_iff.mpr ⟨T₁, h1P, he1⟩)).symm
    · exact hP.2 h1P h2P hne

theorem IsTrianglePacking.disjoint_of_disjoint_packEdges {G : SimpleGraph V}
    {P₁ P₂ : Finset (Finset V)} (hP₁ : IsTrianglePacking G P₁)
    (hdisj : Disjoint (packEdges P₁) (packEdges P₂)) : Disjoint P₁ P₂ := by
  rw [Finset.disjoint_left]
  intro T hT1 hT2
  obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three (hP₁.1 T hT1).card_eq
  exact Finset.disjoint_left.mp hdisj
    (mem_packEdges_iff.mpr ⟨T, hT1, he⟩)
    (mem_packEdges_iff.mpr ⟨T, hT2, he⟩)

theorem IsTrianglePacking.union {G : SimpleGraph V} {P₁ P₂ : Finset (Finset V)}
    (hP₁ : IsTrianglePacking G P₁) (hP₂ : IsTrianglePacking G P₂)
    (hdisj : Disjoint (packEdges P₁) (packEdges P₂)) :
    IsTrianglePacking G (P₁ ∪ P₂) := by
  refine ⟨?_, ?_⟩
  · intro T hT
    rw [Finset.mem_union] at hT
    rcases hT with h | h
    · exact hP₁.1 T h
    · exact hP₂.1 T h
  · intro T₁ h1 T₂ h2 hne
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hP₁.2 h1 h2 hne
    · exact Finset.disjoint_left.mpr fun e he1 he2 =>
        Finset.disjoint_left.mp hdisj
          (mem_packEdges_iff.mpr ⟨T₁, h1, he1⟩)
          (mem_packEdges_iff.mpr ⟨T₂, h2, he2⟩)
    · exact (Finset.disjoint_left.mpr fun e he2 he1 =>
        Finset.disjoint_left.mp hdisj
          (mem_packEdges_iff.mpr ⟨T₂, h2, he2⟩)
          (mem_packEdges_iff.mpr ⟨T₁, h1, he1⟩)).symm
    · exact hP₂.2 h1 h2 hne


theorem IsTrianglePacking.packEdges_sdiff {G : SimpleGraph V}
    {P S : Finset (Finset V)} (hP : IsTrianglePacking G P) (hSP : S ⊆ P) :
    packEdges (P \ S) = packEdges P \ packEdges S := by
  ext e
  simp only [mem_packEdges_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨T, ⟨hTP, hTS⟩, heT⟩
    refine ⟨⟨T, hTP, heT⟩, ?_⟩
    rintro ⟨T', hT'S, heT'⟩
    have hEq := owner_eq_of_mem_triEdges hP hTP (hSP hT'S) heT heT'
    exact hTS (hEq ▸ hT'S)
  · rintro ⟨⟨T, hTP, heT⟩, hnotS⟩
    refine ⟨T, ⟨hTP, fun hTS => hnotS ⟨T, hTS, heT⟩⟩, heT⟩

theorem IsTrianglePacking.disjoint_triEdges_packEdges_erase {G : SimpleGraph V}
    {P : Finset (Finset V)} (hP : IsTrianglePacking G P) {T : Finset V} (hTP : T ∈ P) :
    Disjoint (triEdges T) (packEdges (P.erase T)) := by
  rw [Finset.disjoint_left]
  intro e heT heP
  obtain ⟨T', hT'mem, heT'⟩ := mem_packEdges_iff.mp heP
  rw [Finset.mem_erase] at hT'mem
  exact hT'mem.1 (owner_eq_of_mem_triEdges hP hT'mem.2 hTP heT' heT)

theorem IsTrianglePacking.packEdges_erase {G : SimpleGraph V}
    {P : Finset (Finset V)} (hP : IsTrianglePacking G P) {T : Finset V} (hTP : T ∈ P) :
    packEdges (P.erase T) = packEdges P \ triEdges T := by
  have hEq : P.erase T = P \ {T} := by ext S; simp [Finset.mem_erase, Finset.mem_sdiff, and_comm]
  rw [hEq, hP.packEdges_sdiff (Finset.singleton_subset_iff.mpr hTP), packEdges_singleton]

theorem isNClique_deleteEdges_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} {T : Finset V} :
    (G.deleteEdges (S : Set (Sym2 V))).IsNClique 3 T ↔
      G.IsNClique 3 T ∧ Disjoint (triEdges T) S := by
  constructor
  · intro hT
    refine ⟨hT.mono (SimpleGraph.deleteEdges_le _), ?_⟩
    rw [Finset.disjoint_left]
    intro e heT heS
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_triEdges_iff.mp heT
    have hadj := hT.isClique hu hv huv
    rw [SimpleGraph.deleteEdges_adj] at hadj
    exact hadj.2 (Finset.mem_coe.mpr heS)
  · rintro ⟨hT, hdisj⟩
    refine ⟨fun u hu v hv huv => ?_, hT.card_eq⟩
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hT.isClique hu hv huv, ?_⟩
    intro hmem
    exact Finset.disjoint_left.mp hdisj (mem_triEdges_mk_iff.mpr ⟨hu, hv, huv⟩)
      (Finset.mem_coe.mp hmem)

theorem isTrianglePacking_deleteEdges_iff {G : SimpleGraph V} {S : Finset (Sym2 V)}
    {P : Finset (Finset V)} :
    IsTrianglePacking (G.deleteEdges (S : Set (Sym2 V))) P ↔
      IsTrianglePacking G P ∧ Disjoint (packEdges P) S := by
  constructor
  · intro hP
    refine ⟨⟨fun T hT => (isNClique_deleteEdges_iff.mp (hP.1 T hT)).1, hP.2⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro e heP heS
    obtain ⟨T, hTP, heT⟩ := mem_packEdges_iff.mp heP
    exact Finset.disjoint_left.mp (isNClique_deleteEdges_iff.mp (hP.1 T hTP)).2 heT heS
  · rintro ⟨hP, hdisj⟩
    refine ⟨fun T hT => isNClique_deleteEdges_iff.mpr ⟨hP.1 T hT, ?_⟩, hP.2⟩
    exact Finset.disjoint_left.mpr fun e heT heS =>
      Finset.disjoint_left.mp hdisj (mem_packEdges_iff.mpr ⟨T, hT, heT⟩) heS

/-- An edge set `E` is a triangle cover of `G` if it hits every triangle of `G`. -/
def IsTriangleCover (G : SimpleGraph V) (E : Finset (Sym2 V)) : Prop :=
  ∀ T : Finset V, G.IsNClique 3 T → ¬ Disjoint (triEdges T) E

instance instDecidablePredIsTriangleCover (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    DecidablePred (IsTriangleCover G) := fun E =>
  decidable_of_iff (∀ T ∈ triFinset G, ¬ Disjoint (triEdges T) E) (by
    simp [IsTriangleCover])

/-- `G` can be made triangle-free by deleting at most `m` edges. -/
def CanBeMadeTriangleFree (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ E : Finset (Sym2 V), E.card ≤ m ∧ (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3

theorem isTriangleCover_iff_cliqueFree_deleteEdges {G : SimpleGraph V} {E : Finset (Sym2 V)} :
    IsTriangleCover G E ↔ (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3 := by
  simp only [IsTriangleCover, SimpleGraph.CliqueFree, isNClique_deleteEdges_iff, not_and]

theorem isTriangleCover_inter_edgeFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    {E : Finset (Sym2 V)} (hE : IsTriangleCover G E) :
    IsTriangleCover G (E ∩ G.edgeFinset) := by
  intro T hT hdisj
  apply hE T hT
  rw [Finset.disjoint_left]
  intro e heT heE
  exact Finset.disjoint_left.mp hdisj heT
    (Finset.mem_inter.mpr ⟨heE, triEdges_subset_edgeFinset_of_isNClique hT heT⟩)

theorem isTriangleCover_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsTriangleCover G G.edgeFinset := by
  intro T hT hdisj
  obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three hT.card_eq
  exact Finset.disjoint_left.mp hdisj he (triEdges_subset_edgeFinset_of_isNClique hT he)

end TrianglesAndPackings

section Invariants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of all triangle packings of `G`. -/
def packingsFinset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Finset V)) :=
  (triFinset G).powerset.filter (IsTrianglePacking G)

theorem mem_packingsFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset V)} : P ∈ packingsFinset G ↔ IsTrianglePacking G P := by
  simp only [packingsFinset, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro hP T hT
  exact mem_triFinset_iff.mpr (hP.1 T hT)

theorem packingsFinset_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] :
    (packingsFinset G).Nonempty :=
  ⟨∅, mem_packingsFinset_iff.mpr (isTrianglePacking_empty G)⟩

/-- Maximum triangle packing number `nu(G)`. -/
def nu (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (packingsFinset G).sup Finset.card

theorem card_le_nu {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset V)}
    (hP : IsTrianglePacking G P) : P.card ≤ nu G :=
  Finset.le_sup (f := Finset.card) (mem_packingsFinset_iff.mpr hP)

theorem exists_max_packing (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : Finset (Finset V), IsTrianglePacking G P ∧ P.card = nu G := by
  obtain ⟨P, hPmem, hPeq⟩ :=
    Finset.exists_mem_eq_sup (packingsFinset G) (packingsFinset_nonempty G) Finset.card
  exact ⟨P, mem_packingsFinset_iff.mp hPmem, hPeq.symm⟩

/-- The finset of all triangle covers of `G` contained in `G.edgeFinset`. -/
def coversFinset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter (IsTriangleCover G)

theorem mem_coversFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {E : Finset (Sym2 V)} :
    E ∈ coversFinset G ↔ E ⊆ G.edgeFinset ∧ IsTriangleCover G E := by
  simp [coversFinset]

theorem coversFinset_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] :
    (coversFinset G).Nonempty :=
  ⟨G.edgeFinset, mem_coversFinset_iff.mpr ⟨Subset.rfl, isTriangleCover_edgeFinset G⟩⟩

/-- Minimum triangle edge-cover number `tau(G)`. -/
def tau (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((coversFinset G).image Finset.card).min' ((coversFinset_nonempty G).image Finset.card)

theorem tau_le_card {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hE : IsTriangleCover G E) : tau G ≤ E.card := by
  have hmem : E ∩ G.edgeFinset ∈ coversFinset G :=
    mem_coversFinset_iff.mpr ⟨Finset.inter_subset_right, isTriangleCover_inter_edgeFinset hE⟩
  have hle1 : tau G ≤ (E ∩ G.edgeFinset).card :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card hmem)
  exact hle1.trans (Finset.card_le_card Finset.inter_subset_left)

theorem exists_min_cover_subset (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ E : Finset (Sym2 V), E ⊆ G.edgeFinset ∧ IsTriangleCover G E ∧ E.card = tau G := by
  have hmem := Finset.min'_mem ((coversFinset G).image Finset.card)
    ((coversFinset_nonempty G).image Finset.card)
  obtain ⟨E, hEc, hEcard⟩ := Finset.mem_image.mp hmem
  obtain ⟨hsub, hcov⟩ := mem_coversFinset_iff.mp hEc
  exact ⟨E, hsub, hcov, hEcard⟩

theorem exists_min_cover (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ E : Finset (Sym2 V), IsTriangleCover G E ∧ E.card = tau G := by
  obtain ⟨E, _, hcov, hcard⟩ := exists_min_cover_subset G
  exact ⟨E, hcov, hcard⟩


theorem canBeMadeTriangleFree_of_tau_le {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hm : tau G ≤ m) : CanBeMadeTriangleFree G m := by
  obtain ⟨E, hcov, hcard⟩ := exists_min_cover G
  exact ⟨E, hcard.le.trans hm, isTriangleCover_iff_cliqueFree_deleteEdges.mp hcov⟩


end Invariants

section ClusterDecomposition

variable {V : Type*} [DecidableEq V]

/-- The triangle edge-intersection graph of `G`: vertices are triangles of `G`,
and two distinct triangles are adjacent iff they share an edge. -/
def triInterGraph (G : SimpleGraph V) :
    SimpleGraph { T : Finset V // G.IsNClique 3 T } where
  Adj T₁ T₂ := T₁ ≠ T₂ ∧ ¬ Disjoint (triEdges T₁.1) (triEdges T₂.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelTriInterGraph (G : SimpleGraph V) :
    DecidableRel (triInterGraph G).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

variable [Fintype V]

/-- The number `c_Delta(G)` of connected components of the triangle
edge-intersection graph of `G`. -/
def cDelta (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Fintype.card (triInterGraph G).ConnectedComponent


/-- The finset of triangles belonging to connected component `C` of `triInterGraph G`. -/
def compTris (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (triInterGraph G).ConnectedComponent) : Finset (Finset V) :=
  (triFinset G).filter (fun T =>
    if hT : G.IsNClique 3 T then (⟨T, hT⟩ : { S : Finset V // G.IsNClique 3 S }) ∈ C.supp else False)

theorem mem_compTris_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (triInterGraph G).ConnectedComponent} {T : Finset V} :
    T ∈ compTris G C ↔
      ∃ hT : G.IsNClique 3 T, (triInterGraph G).connectedComponentMk ⟨T, hT⟩ = C := by
  simp only [compTris, Finset.mem_filter, mem_triFinset_iff]
  constructor
  · rintro ⟨hT, hEq⟩
    simp only [hT, ↓reduceDIte, SimpleGraph.ConnectedComponent.mem_supp_iff] at hEq
    exact ⟨hT, hEq⟩
  · rintro ⟨hT, hEq⟩
    exact ⟨hT, by simp [hT, SimpleGraph.ConnectedComponent.mem_supp_iff, hEq]⟩

/-- The edge support of triangle cluster `C`. -/
def compEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (triInterGraph G).ConnectedComponent) : Finset (Sym2 V) :=
  packEdges (compTris G C)

/-- The subgraph of `G` spanned by the edges of triangles in cluster `C`. -/
def compGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (triInterGraph G).ConnectedComponent) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (compEdges G C : Set (Sym2 V))


end ClusterDecomposition


section LexOptimal

variable {V : Type*} [DecidableEq V]


end LexOptimal


section IndependentDomains

variable {V : Type*} [DecidableEq V]


end IndependentDomains


section ColoringCalculus


end ColoringCalculus


section KonigBipartite

variable {α β : Type*}


end KonigBipartite

end TuzaEndToEnd

end TuzaBelowEightThirds


