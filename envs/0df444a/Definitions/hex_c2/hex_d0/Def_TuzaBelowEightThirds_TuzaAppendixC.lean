-- Prove2me | Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
-- name    : TuzaBelowEightThirds_TuzaAppendixC
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T10:58:18.836558+00:00
-- url     : https://prove2.me/theorems/c2d0fed7-b354-50df-a159-0bb496e6ad91
-- title:
--   Marked Triangle Packings, Tetrahedral Marks, and Exchange Ownership Infrastructure
-- statement:
--   Foundational structures, predicates, and ownership API for marked triangle packings in a finite simple graph $G_0 = (V, E)$, formalizing Definition C.1 and the auxiliary predicates for Lemma C.2.
--
--   - **Tetrahedron geometry (`tetEdges`, `EdgesVertexDisjoint`, `isNClique_three_of_subset_four`):** represents the edge set of a $4$-vertex clique $K_4$, defines vertex-disjointness of two unordered edges (opposite edges in a $K_4$), and records that every $3$-vertex subset of a $K_4$ forms a triangle face.
--   - **Marked packing structures (`TetData`, `tetPackEdges`, `MarkedPacking`, `MarkedPacking.ofTriMarks`):** packages a $K_4$ vertex set together with two designated opposite edges (`TetData`), and defines a marked packing $(\mathcal{N}, \mathcal{M}, \mathcal{U})$ consisting of a base triangle packing $\mathcal{N}$, a pairwise edge-disjoint family $\mathcal{M}$ of triangle marks each sharing exactly one occupied edge (its spine) with $E(\mathcal{N})$, and a pairwise edge-disjoint family $\mathcal{U}$ of $K_4$ tetrahedral marks each intersecting $E(\mathcal{N})$ in all three edges of a single owner face $T \in \mathcal{N}$ and carrying two opposite designated edges disjoint from $E(\mathcal{M})$. The constructor `MarkedPacking.ofTriMarks` builds the triangle-mark-only case $\mathcal{U} = \varnothing$ used in Section 6.
--   - **Ownership and replacement predicates (`triMarksOf`, `tetMarksOf`, `markCount`, `triMarksOwnedBy`, `tetMarksOwnedBy`, `IsStep2Repl`):** partitions marks by their unique owner triangle in $\mathcal{N}$ (establishing uniqueness of owners and at most one tetrahedral mark per owner), counts the $2$ free edges of each triangle mark, and defines `IsStep2Repl` characterizing valid Step 2 replacement triangles avoiding an uncovered triangle $J$ (either the owned triangle mark or the opposite tetrahedral face avoiding the edge shared with $J$).
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix C (TuzaAppendixC.lean)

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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TetrahedronGeometry

variable {V : Type*} [DecidableEq V]

/-- The finset of unordered edges of a vertex set `u` (used for `K_4` tetrahedra). -/
def tetEdges (u : Finset V) : Finset (Sym2 V) :=
  triEdges u

@[simp]
theorem tetEdges_eq_triEdges (u : Finset V) : tetEdges u = triEdges u :=
  rfl

@[simp]
theorem mem_tetEdges_iff {u : Finset V} {e : Sym2 V} :
    e ∈ tetEdges u ↔ ∃ x ∈ u, ∃ y ∈ u, x ≠ y ∧ s(x, y) = e :=
  mem_triEdges_iff

@[simp]
theorem mem_tetEdges_mk_iff {u : Finset V} {x y : V} :
    s(x, y) ∈ tetEdges u ↔ x ∈ u ∧ y ∈ u ∧ x ≠ y :=
  mem_triEdges_mk_iff

theorem triEdges_subset_tetEdges {F u : Finset V} (h : F ⊆ u) :
    triEdges F ⊆ tetEdges u :=
  triEdges_mono h

/-- Two edges in `Sym2 V` are vertex-disjoint (opposite edges in a `K_4`). -/
def EdgesVertexDisjoint (e₁ e₂ : Sym2 V) : Prop :=
  ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)


omit [DecidableEq V] in
/-- Every 3-vertex subset of a `K_4` in `G₀` is a triangle in `G₀`. -/
theorem isNClique_three_of_subset_four {G₀ : SimpleGraph V} {u F : Finset V}
    (hu : G₀.IsNClique 4 u) (hFu : F ⊆ u) (hF : F.card = 3) :
    G₀.IsNClique 3 F :=
  ⟨fun _ ha _ hb hab => hu.isClique (hFu ha) (hFu hb) hab, hF⟩

end TetrahedronGeometry


section MarkedPackingDef

/-- A tetrahedron (`K_4` vertex set) equipped with two opposite designated edges. -/
@[ext]
structure TetData (V : Type*) where
  verts : Finset V
  desig1 : Sym2 V
  desig2 : Sym2 V

instance {V : Type*} [DecidableEq V] : DecidableEq (TetData V) := fun a b =>
  decidable_of_iff (a.verts = b.verts ∧ a.desig1 = b.desig1 ∧ a.desig2 = b.desig2)
    ⟨fun ⟨h1, h2, h3⟩ => TetData.ext h1 h2 h3, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩


/-- The union of all edges of tetrahedra in a family `U`. -/
def tetPackEdges {V : Type*} [DecidableEq V] (U : Finset (TetData V)) : Finset (Sym2 V) :=
  U.biUnion (fun u => tetEdges u.verts)

@[simp]
theorem mem_tetPackEdges_iff {V : Type*} [DecidableEq V] {U : Finset (TetData V)} {e : Sym2 V} :
    e ∈ tetPackEdges U ↔ ∃ u ∈ U, e ∈ tetEdges u.verts :=
  Finset.mem_biUnion

/-- A marked triangle packing `(N, M, U)` in a finite simple graph `G₀`
(Appendix C, Definition C.1). -/
structure MarkedPacking {V : Type*} [DecidableEq V] (G₀ : SimpleGraph V) where
  /-- The underlying triangle packing `N`. -/
  N : Finset (Finset V)
  /-- The family `M` of pairwise edge-disjoint triangle marks. -/
  M : Finset (Finset V)
  /-- The family `U` of pairwise edge-disjoint tetrahedral (`K_4`) marks. -/
  U : Finset (TetData V)
  /-- `N` is a triangle packing in `G₀`. -/
  N_packing : IsTrianglePacking G₀ N
  /-- `M` is a triangle packing in `G₀`. -/
  M_packing : IsTrianglePacking G₀ M
  /-- Every triangle mark `σ ∈ M` contains exactly one occupied edge (its spine). -/
  M_inter_card : ∀ σ ∈ M, (triEdges σ ∩ packEdges N).card = 1
  /-- Every tetrahedral mark `u ∈ U` is a `K_4` in `G₀`. -/
  U_clique : ∀ u ∈ U, G₀.IsNClique 4 u.verts
  /-- Distinct tetrahedral marks in `U` are pairwise edge-disjoint. -/
  U_disj :
    (U : Set (TetData V)).Pairwise (fun u₁ u₂ => Disjoint (tetEdges u₁.verts) (tetEdges u₂.verts))
  /-- For each `u ∈ U`, the occupied edges of `u` are precisely the three edges of a face
  belonging to `N` (its owner). -/
  U_owner : ∀ u ∈ U, ∃ T ∈ N, tetEdges u.verts ∩ packEdges N = triEdges T
  /-- First designated edge of `u ∈ U` lies in `tetEdges u.verts`. -/
  U_desig1_mem : ∀ u ∈ U, u.desig1 ∈ tetEdges u.verts
  /-- Second designated edge of `u ∈ U` lies in `tetEdges u.verts`. -/
  U_desig2_mem : ∀ u ∈ U, u.desig2 ∈ tetEdges u.verts
  /-- The two designated edges of `u ∈ U` are vertex-disjoint (opposite in `u`). -/
  U_desig_vdisj : ∀ u ∈ U, EdgesVertexDisjoint u.desig1 u.desig2
  /-- First designated edge of `u ∈ U` does not lie in `packEdges M`. -/
  U_desig1_notMem_M : ∀ u ∈ U, u.desig1 ∉ packEdges M
  /-- Second designated edge of `u ∈ U` does not lie in `packEdges M`. -/
  U_desig2_notMem_M : ∀ u ∈ U, u.desig2 ∉ packEdges M

/-- Convenience constructor for a marked packing with no tetrahedral marks (`U = ∅`),
for direct use in Section 6 (Lemma `lem:f-bound`). -/
def MarkedPacking.ofTriMarks {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}
    (N M : Finset (Finset V))
    (hN : IsTrianglePacking G₀ N)
    (hM : IsTrianglePacking G₀ M)
    (hinter : ∀ σ ∈ M, (triEdges σ ∩ packEdges N).card = 1) :
    MarkedPacking G₀ where
  N := N
  M := M
  U := ∅
  N_packing := hN
  M_packing := hM
  M_inter_card := hinter
  U_clique := by simp
  U_disj := by simp
  U_owner := by simp
  U_desig1_mem := by simp
  U_desig2_mem := by simp
  U_desig_vdisj := by simp
  U_desig1_notMem_M := by simp
  U_desig2_notMem_M := by simp

end MarkedPackingDef


section OwnershipAndIntersection

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

/-- The triangle marks in `mp.M` owned by a packing triangle `T`. -/
def triMarksOf (mp : MarkedPacking G₀) (T : Finset V) : Finset (Finset V) :=
  mp.M.filter (fun σ => ¬ Disjoint (triEdges σ) (triEdges T))

/-- The tetrahedral marks in `mp.U` owned by a packing triangle `T`. -/
def tetMarksOf (mp : MarkedPacking G₀) (T : Finset V) : Finset (TetData V) :=
  mp.U.filter (fun u => ¬ Disjoint (tetEdges u.verts) (triEdges T))

/-- Total number of marks owned by `T`. -/
def markCount (mp : MarkedPacking G₀) (T : Finset V) : ℕ :=
  (triMarksOf mp T).card + (tetMarksOf mp T).card

/-- The triangle marks in `mp.M` owned by triangles in `X`. -/
def triMarksOwnedBy (mp : MarkedPacking G₀) (X : Finset (Finset V)) : Finset (Finset V) :=
  mp.M.filter (fun σ => ¬ Disjoint (triEdges σ) (packEdges X))

/-- The tetrahedral marks in `mp.U` owned by triangles in `X`. -/
def tetMarksOwnedBy (mp : MarkedPacking G₀) (X : Finset (Finset V)) : Finset (TetData V) :=
  mp.U.filter (fun u => ¬ Disjoint (tetEdges u.verts) (packEdges X))

theorem triMarksOwnedBy_singleton (mp : MarkedPacking G₀) (T : Finset V) :
    triMarksOwnedBy mp {T} = triMarksOf mp T := by
  simp [triMarksOwnedBy, triMarksOf]

theorem tetMarksOwnedBy_singleton (mp : MarkedPacking G₀) (T : Finset V) :
    tetMarksOwnedBy mp {T} = tetMarksOf mp T := by
  ext u
  simp only [tetMarksOwnedBy, tetMarksOf, packEdges_singleton, Finset.mem_filter]

theorem tet_owner_subset (mp : MarkedPacking G₀) {u : TetData V} {T : Finset V}
    (hTN : T ∈ mp.N) (heq : tetEdges u.verts ∩ packEdges mp.N = triEdges T) :
    T ⊆ u.verts := by
  intro v hv
  have hTcard : T.card = 3 := (mp.N_packing.1 T hTN).card_eq
  have herase : (T.erase v).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hv, hTcard]
    omega
  obtain ⟨w, hw⟩ := herase
  rw [Finset.mem_erase] at hw
  have heT : s(v, w) ∈ triEdges T := mem_triEdges_mk_iff.mpr ⟨hv, hw.2, Ne.symm hw.1⟩
  have heu : s(v, w) ∈ tetEdges u.verts := (Finset.mem_inter.mp (heq ▸ heT)).1
  exact (mem_tetEdges_mk_iff.mp heu).1

theorem tet_owner_unique (mp : MarkedPacking G₀) {u : TetData V} {T : Finset V}
    (hu : u ∈ mp.U) (hTN : T ∈ mp.N) (hmeet : ¬ Disjoint (tetEdges u.verts) (triEdges T)) :
    tetEdges u.verts ∩ packEdges mp.N = triEdges T ∧ T ⊆ u.verts := by
  obtain ⟨T₀, hT₀N, hT₀eq⟩ := mp.U_owner u hu
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨e, heu, heT⟩ := hmeet
  have heN : e ∈ packEdges mp.N := mem_packEdges_iff.mpr ⟨T, hTN, heT⟩
  have heT₀ : e ∈ triEdges T₀ := hT₀eq ▸ Finset.mem_inter.mpr ⟨heu, heN⟩
  have hEq : T = T₀ := owner_eq_of_mem_triEdges mp.N_packing hTN hT₀N heT heT₀
  subst hEq
  exact ⟨hT₀eq, tet_owner_subset mp hTN hT₀eq⟩


theorem tri_owner_eq_of_mem (mp : MarkedPacking G₀) {σ T₁ T₂ : Finset V}
    (hT₁ : T₁ ∈ mp.N) (hT₂ : T₂ ∈ mp.N)
    (h1 : σ ∈ triMarksOf mp T₁) (h2 : σ ∈ triMarksOf mp T₂) :
    T₁ = T₂ := by
  rw [triMarksOf, Finset.mem_filter] at h1 h2
  obtain ⟨e₁, he₁σ, he₁T⟩ := Finset.not_disjoint_iff.mp h1.2
  obtain ⟨e₂, he₂σ, he₂T⟩ := Finset.not_disjoint_iff.mp h2.2
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (mp.M_inter_card σ h1.1)
  have h1eq : e₁ = e₀ :=
    Finset.mem_singleton.mp (he₀ ▸ Finset.mem_inter.mpr ⟨he₁σ, mem_packEdges_iff.mpr ⟨T₁, hT₁, he₁T⟩⟩)
  have h2eq : e₂ = e₀ :=
    Finset.mem_singleton.mp (he₀ ▸ Finset.mem_inter.mpr ⟨he₂σ, mem_packEdges_iff.mpr ⟨T₂, hT₂, he₂T⟩⟩)
  rw [h1eq] at he₁T
  rw [h2eq] at he₂T
  exact owner_eq_of_mem_triEdges mp.N_packing hT₁ hT₂ he₁T he₂T

theorem tet_owner_eq_of_mem (mp : MarkedPacking G₀) {u : TetData V} {T₁ T₂ : Finset V}
    (hT₁ : T₁ ∈ mp.N) (hT₂ : T₂ ∈ mp.N)
    (h1 : u ∈ tetMarksOf mp T₁) (h2 : u ∈ tetMarksOf mp T₂) :
    T₁ = T₂ := by
  rw [tetMarksOf, Finset.mem_filter] at h1 h2
  have hEq1 := (tet_owner_unique mp h1.1 hT₁ h1.2).1
  have hEq2 := (tet_owner_unique mp h2.1 hT₂ h2.2).1
  exact triEdges_inj (mp.N_packing.1 T₁ hT₁).card_eq (mp.N_packing.1 T₂ hT₂).card_eq
    (hEq1.symm.trans hEq2)

/-- Every triangle mark `σ ∈ mp.M` has a unique owner `T ∈ mp.N`. -/
theorem exists_unique_tri_owner (mp : MarkedPacking G₀) {σ : Finset V} (hσ : σ ∈ mp.M) :
    ∃! T, T ∈ mp.N ∧ σ ∈ triMarksOf mp T := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (mp.M_inter_card σ hσ)
  have hemem : e ∈ triEdges σ ∩ packEdges mp.N := he ▸ Finset.mem_singleton_self e
  rw [Finset.mem_inter] at hemem
  obtain ⟨T, hTN, heT⟩ := mem_packEdges_iff.mp hemem.2
  have hmem : σ ∈ triMarksOf mp T :=
    Finset.mem_filter.mpr ⟨hσ, Finset.not_disjoint_iff.mpr ⟨e, hemem.1, heT⟩⟩
  exact ⟨T, ⟨hTN, hmem⟩, fun T' ⟨hT'N, hmem'⟩ => tri_owner_eq_of_mem mp hT'N hTN hmem' hmem⟩

/-- Every tetrahedral mark `u ∈ mp.U` has a unique owner `T ∈ mp.N`. -/
theorem exists_unique_tet_owner (mp : MarkedPacking G₀) {u : TetData V} (hu : u ∈ mp.U) :
    ∃! T, T ∈ mp.N ∧ u ∈ tetMarksOf mp T := by
  obtain ⟨T, hTN, hTeq⟩ := mp.U_owner u hu
  obtain ⟨e, heT⟩ := triEdges_nonempty_of_card_three (mp.N_packing.1 T hTN).card_eq
  have heu : e ∈ tetEdges u.verts := (Finset.mem_inter.mp (hTeq ▸ heT)).1
  have hmem : u ∈ tetMarksOf mp T :=
    Finset.mem_filter.mpr ⟨hu, Finset.not_disjoint_iff.mpr ⟨e, heu, heT⟩⟩
  exact ⟨T, ⟨hTN, hmem⟩, fun T' ⟨hT'N, hmem'⟩ => tet_owner_eq_of_mem mp hT'N hTN hmem' hmem⟩


/-- Every packing triangle `T ∈ mp.N` owns at most one tetrahedral mark. -/
theorem card_tetMarksOf_le_one (mp : MarkedPacking G₀) {T : Finset V} (hTN : T ∈ mp.N) :
    (tetMarksOf mp T).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u₁ hu₁ u₂ hu₂
  rw [tetMarksOf, Finset.mem_filter] at hu₁ hu₂
  have h1 := (tet_owner_unique mp hu₁.1 hTN hu₁.2).1
  have h2 := (tet_owner_unique mp hu₂.1 hTN hu₂.2).1
  by_contra hne
  obtain ⟨e, heT⟩ := triEdges_nonempty_of_card_three (mp.N_packing.1 T hTN).card_eq
  have he1 : e ∈ tetEdges u₁.verts := (Finset.mem_inter.mp (h1 ▸ heT)).1
  have he2 : e ∈ tetEdges u₂.verts := (Finset.mem_inter.mp (h2 ▸ heT)).1
  exact Finset.disjoint_left.mp (mp.U_disj hu₁.1 hu₂.1 hne) he1 he2


end OwnershipAndIntersection


section GeneralExchange

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


 theorem card_filter_mem_le_one_of_pairwise_disjoint {α : Type*} [DecidableEq α]
    (S : Finset α) (edges : α → Finset (Sym2 V))
    (hpw : (S : Set α).Pairwise (fun x y => Disjoint (edges x) (edges y))) (e : Sym2 V) :
    (S.filter (fun x => e ∈ edges x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  by_contra hne
  exact Finset.disjoint_left.mp (hpw hx.1 hy.1 hne) hx.2 hy.2


end GeneralExchange


section Step1

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

 theorem card_sdiff_packEdges_of_mem_M (mp : MarkedPacking G₀) {σ : Finset V}
    (hσ : σ ∈ mp.M) : (triEdges σ \ packEdges mp.N).card = 2 := by
  have hsum := Finset.card_union_of_disjoint
    (Finset.disjoint_sdiff_inter (triEdges σ) (packEdges mp.N))
  rw [Finset.sdiff_union_inter, card_triEdges_of_card_three (mp.M_packing.1 σ hσ).card_eq,
    mp.M_inter_card σ hσ] at hsum
  omega


end Step1


section Step2

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


/-- Predicate characterizing a valid Step 2 replacement triangle `R` for `T ∈ X` avoiding `J`. -/
 def IsStep2Repl (mp : MarkedPacking G₀) (J : Finset V) (T R : Finset V) : Prop :=
  (R ∈ triMarksOf mp T) ∨
  (∃ u ∈ tetMarksOf mp T, ∃ a b z x : V,
    a ≠ b ∧ a ≠ z ∧ a ≠ x ∧ b ≠ z ∧ b ≠ x ∧ z ≠ x ∧
    u.verts = {a, b, z, x} ∧ T = {a, b, z} ∧
    ((u.desig1 = s(a, b) ∧ u.desig2 = s(z, x)) ∨
      (u.desig1 = s(z, x) ∧ u.desig2 = s(a, b))) ∧
    s(a, z) ∈ triEdges J ∧ R = {b, z, x})


end Step2


section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]


end MainTheorems

end TuzaEndToEnd

end TuzaBelowEightThirds


