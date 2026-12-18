-- Prove2me | Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
-- name    : TuzaBelowEightThirds_TuzaAppendixA_part1
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T11:00:31.288736+00:00
-- url     : https://prove2.me/theorems/8c0b0f65-586d-5a8e-aed8-d1e1a22fc634
-- title:
--   Regional-bound domains, four-face case taxonomy, position swaps, and initial boundary rules (Appendix A, part 1/2)
-- statement:
--   This module introduces the geometric primitives, packing decompositions, four-face domain taxonomy, position-exchange operators, and initial two-coloring rules underlying the regional cover bound and boundary decomposition of Appendix A for a finite simple graph $G = (V, E)$ with triangle packings $(O, A, P)$.
--
--   - **Triangle geometry helpers:** `oppositeEdgeSet` collects all edges joining $R \setminus T$ to $T \setminus R$ (the singleton opposite edge for two distinct triangles sharing a spine), accompanied by structural lemmas showing that 2-colorable edge sets are triangle-free and that two distinct edge-sharing triangles destructure uniquely as $\{u, v, z\}$ and $\{u, v, x\}$ with shared edge $uv$.
--   - **Root pairing and link subsets:** Relative to a root packing $O$, an outer-page packing $A$ of 1-blue triangles, and a source family $Q_s$ of 1-red triangles in $H = G - E(A)$, the sets `pairedRoots`, `unpairedRoots`, `touchedPairedRoots`, `untouchedPairedRoots`, and `links` partition roots and identify link sources. The maps `outerPageOf` and `rootOfOuter` establish a bijection between paired roots and $A$, while `spineEdgeSet` and `spineOf` extract the unique spine edge shared by each paired root and its outer page.
--   - **Four-face domain taxonomy:** The inductive type `FourFaceCase` classifies any four-triangle chain $(T_1, T_2, T_3, T_4)$ (with consecutive pairs sharing an edge and nonconsecutive pairs edge-disjoint) into three isomorphism types, paired with `fourFaceBase` (planned base cover edges) and `fourFaceExtra` (planned conditional extra edges).
--   - **Position swaps and initial coloring rules:** `swapO` and `swapA` exchange paired roots in a subset $S$ with their outer pages. The edge sets `selectedBases`, `E0` ($E(O) \cup E(A)$ plus selected bases), `Phi` (present opposite edges outside $E_0$), `E_init` ($E_0 \cup \Phi$), `allSpines`, `designatedPositions`, `ordinaryPositions`, and `unmarkedSpines` define the initial two-coloring rule list `initRules` (selecting edges of $E_{\mathrm{init}}$ when noncrossing and unmarked spines when crossing).
--   - **Free pages and boundary triangles:** `IsFreePageA` and `hasFreePage` define free pages in $H$; `zeroFreePageSources`, `sourceGatesA`, and `zeroFreePageGateRules` capture the weight-8 crossing rules on gates of sources without free pages; and `IsBoundaryTri` defines a boundary triangle $T$ with edge set $\{g, e, \rho\}$ consisting of a red outer gate $g \in E(A) \setminus E(O)$, a blue edge $e$ on an unpaired root avoiding zero-free-page sources, and a red edge $\rho \notin E_{\mathrm{init}}$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A (TuzaAppendixA.lean)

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


/-- A 2-colorable edge set cannot contain all three edges of any triangle. -/
theorem not_triEdges_subset_of_two_colorable {E : Finset (Sym2 V)}
    (h2 : ∃ f : V → Bool, ∀ e ∈ E, isCross f e = true)
    {T : Finset V} (hT : T.card = 3) : ¬ triEdges T ⊆ E := by
  intro hsub
  obtain ⟨f, hf⟩ := h2
  obtain ⟨e, heT, hnc⟩ := exists_noncross_edge_of_tri hT f
  have hc := hf e (hsub heT)
  rw [hnc] at hc
  exact Bool.false_ne_true hc

/-- Two distinct triangles sharing an edge destructure as `{u, v, z}` and
`{u, v, x}` with `u, v, z, x` pairwise distinct and unique shared edge `s(u, v)`. -/
theorem two_tris_sharing_edge_destruct {T₁ T₂ : Finset V}
    (hT₁ : T₁.card = 3) (hT₂ : T₂.card = 3) (hne : T₁ ≠ T₂)
    (hmeet : ¬ Disjoint (triEdges T₁) (triEdges T₂)) :
    ∃ u v z x : V,
      u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ u ≠ x ∧ v ≠ x ∧ z ≠ x ∧
      T₁ = {u, v, z} ∧ T₂ = {u, v, x} ∧
      triEdges T₁ ∩ triEdges T₂ = {s(u, v)} := by
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨e, he1, he2⟩ := hmeet
  obtain ⟨u, _, v, _, huv, rfl⟩ := mem_triEdges_iff.mp he1
  obtain ⟨z, _, huz, hvz, hT1eq, hE1eq⟩ := tri_destruct_of_mem_triEdges hT₁ he1
  obtain ⟨x, _, hux, hvx, hT2eq, hE2eq⟩ := tri_destruct_of_mem_triEdges hT₂ he2
  have hzx : z ≠ x := by
    intro h
    apply hne
    rw [hT1eq, hT2eq, h]
  refine ⟨u, v, z, x, huv, huz, hvz, hux, hvx, hzx, hT1eq, hT2eq, ?_⟩
  ext e'
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨h1', h2'⟩
    by_contra hene
    exact hne (eq_of_two_edges_in_tri hT₁ hT₂ hene h1' he1 h2' he2)
  · rintro rfl
    exact ⟨he1, he2⟩

/-- The set of edges joining vertices in `R \ T` to vertices in `T \ R`.
For two distinct triangles sharing a spine, this is the singleton containing
their unique opposite edge. -/
def oppositeEdgeSet (R T : Finset V) : Finset (Sym2 V) :=
  ((R \ T) ×ˢ (T \ R)).image (fun p => s(p.1, p.2))


theorem card_inter_triEdges_eq_one_of_ne_of_not_disjoint {T₁ T₂ : Finset V}
    (hT₁ : T₁.card = 3) (hT₂ : T₂.card = 3) (hne : T₁ ≠ T₂)
    (hmeet : ¬ Disjoint (triEdges T₁) (triEdges T₂)) :
    (triEdges T₁ ∩ triEdges T₂).card = 1 := by
  have hle := card_inter_triEdges_le_one_of_ne hT₁ hT₂ hne
  have hpos : 0 < (triEdges T₁ ∩ triEdges T₂).card := by
    rw [Finset.card_pos]
    exact Finset.not_disjoint_iff_nonempty_inter.mp hmeet
  omega


end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]

/-- Roots in `O` that share an edge with some outer page in `A`. -/
def pairedRoots (O A : Finset (Finset V)) : Finset (Finset V) :=
  O.filter (fun R => ∃ T ∈ A, ¬ Disjoint (triEdges T) (triEdges R))

/-- Roots in `O` that share no edge with any outer page in `A`. -/
def unpairedRoots (O A : Finset (Finset V)) : Finset (Finset V) :=
  O \ pairedRoots O A

/-- The outer page in `A` paired with root `R` (or `∅` if none). -/
noncomputable def outerPageOf (O A : Finset (Finset V)) (R : Finset V) : Finset V :=
  by
    classical
    let _ := O
    exact if h : ∃ T ∈ A, ¬ Disjoint (triEdges T) (triEdges R) then Classical.choose h else ∅

/-- The root in `O` paired with outer page `T` (or `∅` if none). -/
noncomputable def rootOfOuter (O A : Finset (Finset V)) (T : Finset V) : Finset V :=
  by
    classical
    let _ := A
    exact if h : ∃ R ∈ O, ¬ Disjoint (triEdges T) (triEdges R) then Classical.choose h else ∅

/-- The shared edge(s) between a root `R` and its paired outer page. -/
noncomputable def spineEdgeSet (O A : Finset (Finset V)) (R : Finset V) : Finset (Sym2 V) :=
  triEdges R ∩ triEdges (outerPageOf O A R)

/-- Paired roots touched (met in an edge) by at least one source in `Qs`. -/
def touchedPairedRoots (O A Qs : Finset (Finset V)) : Finset (Finset V) :=
  (pairedRoots O A).filter (fun R => ∃ q ∈ Qs, ¬ Disjoint (triEdges q) (triEdges R))

/-- Paired roots avoided by every source in `Qs`. -/
def untouchedPairedRoots (O A Qs : Finset (Finset V)) : Finset (Finset V) :=
  pairedRoots O A \ touchedPairedRoots O A Qs

/-- Sources in `Qs` that meet at least one paired root. -/
def links (O A Qs : Finset (Finset V)) : Finset (Finset V) :=
  Qs.filter (fun q => ∃ R ∈ pairedRoots O A, ¬ Disjoint (triEdges q) (triEdges R))

@[simp]
theorem mem_pairedRoots_iff {O A : Finset (Finset V)} {R : Finset V} :
    R ∈ pairedRoots O A ↔ R ∈ O ∧ ∃ T ∈ A, ¬ Disjoint (triEdges T) (triEdges R) :=
  Finset.mem_filter

theorem pairedRoots_subset (O A : Finset (Finset V)) : pairedRoots O A ⊆ O :=
  Finset.filter_subset _ _

theorem unpairedRoots_subset (O A : Finset (Finset V)) : unpairedRoots O A ⊆ O :=
  Finset.sdiff_subset

theorem mem_unpairedRoots_iff {O A : Finset (Finset V)} {R : Finset V} :
    R ∈ unpairedRoots O A ↔ R ∈ O ∧ Disjoint (triEdges R) (packEdges A) := by
  simp only [unpairedRoots, Finset.mem_sdiff, mem_pairedRoots_iff, not_and, not_exists, not_not]
  constructor
  · rintro ⟨hRO, hno⟩
    refine ⟨hRO, Finset.disjoint_left.mpr fun e heR heA => ?_⟩
    obtain ⟨T, hTA, heT⟩ := mem_packEdges_iff.mp heA
    exact Finset.disjoint_left.mp (hno hRO T hTA) heT heR
  · rintro ⟨hRO, hdisj⟩
    refine ⟨hRO, fun _ T hTA => Finset.disjoint_left.mpr fun e heT heR => ?_⟩
    exact Finset.disjoint_left.mp hdisj heR (mem_packEdges_iff.mpr ⟨T, hTA, heT⟩)

theorem touchedPairedRoots_subset (O A Qs : Finset (Finset V)) :
    touchedPairedRoots O A Qs ⊆ pairedRoots O A :=
  Finset.filter_subset _ _

theorem untouchedPairedRoots_subset (O A Qs : Finset (Finset V)) :
    untouchedPairedRoots O A Qs ⊆ pairedRoots O A :=
  Finset.sdiff_subset

theorem mem_touchedPairedRoots_iff {O A Qs : Finset (Finset V)} {R : Finset V} :
    R ∈ touchedPairedRoots O A Qs ↔
      R ∈ pairedRoots O A ∧ ∃ q ∈ Qs, ¬ Disjoint (triEdges q) (triEdges R) :=
  Finset.mem_filter

theorem mem_untouchedPairedRoots_iff {O A Qs : Finset (Finset V)} {R : Finset V} :
    R ∈ untouchedPairedRoots O A Qs ↔
      R ∈ pairedRoots O A ∧ ∀ q ∈ Qs, Disjoint (triEdges q) (triEdges R) := by
  simp only [untouchedPairedRoots, Finset.mem_sdiff, mem_touchedPairedRoots_iff,
    not_and, not_exists, not_not]
  exact ⟨fun ⟨h, h2⟩ => ⟨h, h2 h⟩, fun ⟨h, h2⟩ => ⟨h, fun _ => h2⟩⟩

@[simp]
theorem mem_links_iff {O A Qs : Finset (Finset V)} {q : Finset V} :
    q ∈ links O A Qs ↔ q ∈ Qs ∧ ∃ R ∈ pairedRoots O A, ¬ Disjoint (triEdges q) (triEdges R) :=
  Finset.mem_filter

theorem outerPageOf_mem_and_meets {O A : Finset (Finset V)} {R : Finset V}
    (hR : R ∈ pairedRoots O A) :
    outerPageOf O A R ∈ A ∧ ¬ Disjoint (triEdges (outerPageOf O A R)) (triEdges R) := by
  classical
  have hex : ∃ T ∈ A, ¬ Disjoint (triEdges T) (triEdges R) := (mem_pairedRoots_iff.mp hR).2
  simpa only [outerPageOf, hex, ↓reduceDIte] using Classical.choose_spec hex

theorem outerPageOf_mem {O A : Finset (Finset V)} {R : Finset V} (hR : R ∈ pairedRoots O A) :
    outerPageOf O A R ∈ A :=
  (outerPageOf_mem_and_meets hR).1

theorem outerPageOf_meets {O A : Finset (Finset V)} {R : Finset V} (hR : R ∈ pairedRoots O A) :
    ¬ Disjoint (triEdges (outerPageOf O A R)) (triEdges R) :=
  (outerPageOf_mem_and_meets hR).2

theorem outerPageOf_eq_of_mem {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    {R T : Finset V} (hRO : R ∈ O) (hTA : T ∈ A)
    (hmeet : ¬ Disjoint (triEdges T) (triEdges R)) :
    outerPageOf O A R = T := by
  have hRp : R ∈ pairedRoots O A := mem_pairedRoots_iff.mpr ⟨hRO, T, hTA, hmeet⟩
  have ⟨hmem, hm⟩ := outerPageOf_mem_and_meets hRp
  exact A_pairs_injective_of_max_O hO hO_max hA hAb _ hmem T hTA R hRO hm hmeet

theorem rootOfOuter_mem_and_meets {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    {T : Finset V} (hTA : T ∈ A) :
    rootOfOuter O A T ∈ pairedRoots O A ∧ ¬ Disjoint (triEdges T) (triEdges (rootOfOuter O A T)) := by
  classical
  obtain ⟨R, ⟨hRO, hmeet⟩, _⟩ := A_pairs_unique_root hO hAb T hTA
  have hex : ∃ R' ∈ O, ¬ Disjoint (triEdges T) (triEdges R') := ⟨R, hRO, hmeet⟩
  have hspec := Classical.choose_spec hex
  have hEq : rootOfOuter O A T = Classical.choose hex := by simp only [rootOfOuter, hex, ↓reduceDIte]
  rw [hEq]
  exact ⟨mem_pairedRoots_iff.mpr ⟨hspec.1, T, hTA, hspec.2⟩, hspec.2⟩

theorem rootOfOuter_eq_of_mem {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    {T R : Finset V} (hTA : T ∈ A) (hRO : R ∈ O)
    (hmeet : ¬ Disjoint (triEdges T) (triEdges R)) :
    rootOfOuter O A T = R := by
  obtain ⟨R₀, _, huniq⟩ := A_pairs_unique_root hO hAb T hTA
  have ⟨hmem, hm⟩ := rootOfOuter_mem_and_meets hO hAb hTA
  exact (huniq _ ⟨pairedRoots_subset O A hmem, hm⟩).trans (huniq R ⟨hRO, hmeet⟩).symm

theorem rootOfOuter_outerPageOf {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    {R : Finset V} (hR : R ∈ pairedRoots O A) :
    rootOfOuter O A (outerPageOf O A R) = R :=
  rootOfOuter_eq_of_mem hO hAb (outerPageOf_mem hR) (pairedRoots_subset O A hR)
    (outerPageOf_meets hR)

theorem outerPageOf_rootOfOuter {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A) (hAb : ∀ T ∈ A, blueCount O T = 1)
    {T : Finset V} (hTA : T ∈ A) :
    outerPageOf O A (rootOfOuter O A T) = T :=
  have ⟨hmem, hm⟩ := rootOfOuter_mem_and_meets hO hAb hTA
  outerPageOf_eq_of_mem hO hO_max hA hAb (pairedRoots_subset O A hmem) hTA hm

theorem outerPageOf_inj {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    {R₁ R₂ : Finset V} (h1 : R₁ ∈ pairedRoots O A) (h2 : R₂ ∈ pairedRoots O A)
    (heq : outerPageOf O A R₁ = outerPageOf O A R₂) : R₁ = R₂ := by
  have h := congrArg (rootOfOuter O A) heq
  rw [rootOfOuter_outerPageOf hO hAb h1, rootOfOuter_outerPageOf hO hAb h2] at h
  exact h

theorem outerPageOf_ne_root {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    {R : Finset V} (hR : R ∈ pairedRoots O A) : outerPageOf O A R ≠ R := by
  intro hEq
  have h1 := hAb (outerPageOf O A R) (outerPageOf_mem hR)
  have h3 := blueCount_of_mem (hO.1 R (pairedRoots_subset O A hR)).card_eq
    (pairedRoots_subset O A hR)
  rw [hEq] at h1
  omega

theorem outerPageOf_disjoint_other_root {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    {R R' : Finset V} (hR : R ∈ pairedRoots O A) (hR'O : R' ∈ O) (hne : R' ≠ R) :
    Disjoint (triEdges (outerPageOf O A R)) (triEdges R') := by
  by_contra hmeet
  have hEq := rootOfOuter_eq_of_mem hO hAb (outerPageOf_mem hR) hR'O hmeet
  rw [rootOfOuter_outerPageOf hO hAb hR] at hEq
  exact hne hEq.symm

theorem outerPageOf_disjoint_O_erase {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    {R : Finset V} (hR : R ∈ pairedRoots O A) :
    Disjoint (triEdges (outerPageOf O A R)) (packEdges (O.erase R)) := by
  rw [Finset.disjoint_left]
  intro e heA heO
  obtain ⟨R', hR'mem, heR'⟩ := mem_packEdges_iff.mp heO
  rw [Finset.mem_erase] at hR'mem
  exact Finset.disjoint_left.mp
    (outerPageOf_disjoint_other_root hO hAb hR hR'mem.2 hR'mem.1) heA heR'

theorem card_pairedRoots_eq {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A) (hAb : ∀ T ∈ A, blueCount O T = 1) :
    (pairedRoots O A).card = A.card := by
  refine Finset.card_bij (fun R _ => outerPageOf O A R) ?_ ?_ ?_
  · intro R hR
    exact outerPageOf_mem hR
  · intro R₁ h1 R₂ h2 heq
    exact outerPageOf_inj hO hAb h1 h2 heq
  · intro T hTA
    exact ⟨rootOfOuter O A T, (rootOfOuter_mem_and_meets hO hAb hTA).1,
      outerPageOf_rootOfOuter hO hO_max hA hAb hTA⟩


theorem spineEdgeSet_nonempty {O A : Finset (Finset V)} {R : Finset V}
    (hR : R ∈ pairedRoots O A) : (spineEdgeSet O A R).Nonempty := by
  rw [spineEdgeSet, ← Finset.not_disjoint_iff_nonempty_inter]
  exact fun hd => outerPageOf_meets hR hd.symm

/-- The unique spine edge shared by paired root `R` and its outer page `outerPageOf O A R`. -/
noncomputable def spineOf (O A : Finset (Finset V)) {R : Finset V}
    (hR : R ∈ pairedRoots O A) : Sym2 V :=
  Classical.choose (spineEdgeSet_nonempty hR)

theorem spineOf_mem_spineEdgeSet {O A : Finset (Finset V)} {R : Finset V}
    (hR : R ∈ pairedRoots O A) : spineOf O A hR ∈ spineEdgeSet O A R :=
  Classical.choose_spec (spineEdgeSet_nonempty hR)

theorem spineEdgeSet_eq_singleton {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    {R : Finset V} (hR : R ∈ pairedRoots O A) :
    spineEdgeSet O A R = {spineOf O A hR} := by
  have hcard : (spineEdgeSet O A R).card = 1 :=
    card_inter_triEdges_eq_one_of_ne_of_not_disjoint
      (hO.1 R (pairedRoots_subset O A hR)).card_eq
      (hA.1 _ (outerPageOf_mem hR)).card_eq
      (outerPageOf_ne_root hO hAb hR).symm
      (fun hd => outerPageOf_meets hR hd.symm)
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcard
  have hmem := spineOf_mem_spineEdgeSet hR
  rw [heq, Finset.mem_singleton] at hmem
  rw [heq, hmem]


/-- Structural classification of a four-face domain `(T₁, T₂, T₃, T₄)`
(outer page, paired root, chosen source, unpaired root) into Cases 1, 2, 3 of
Appendix A, lines 560-575. -/
 inductive FourFaceCase (V : Type*) [DecidableEq V] (T₁ T₂ T₃ T₄ : Finset V)
  | case1 (v w c d x z : V)
      (hvw : v ≠ w) (hvc : v ≠ c) (hvd : v ≠ d) (hvx : v ≠ x) (hvz : v ≠ z)
      (hwc : w ≠ c) (hwd : w ≠ d) (hwx : w ≠ x) (hwz : w ≠ z)
      (hcd : c ≠ d) (hcx : c ≠ x) (hcz : c ≠ z)
      (hdx : d ≠ x) (hdz : d ≠ z) (hxz : x ≠ z)
      (hT₁ : T₁ = {v, c, x}) (hT₂ : T₂ = {v, w, c})
      (hT₃ : T₃ = {v, w, d}) (hT₄ : T₄ = {w, d, z})
  | case2 (v w c d x : V)
      (hvw : v ≠ w) (hvc : v ≠ c) (hvd : v ≠ d) (hvx : v ≠ x)
      (hwc : w ≠ c) (hwd : w ≠ d) (hwx : w ≠ x)
      (hcd : c ≠ d) (hcx : c ≠ x) (hdx : d ≠ x)
      (hT₁ : T₁ = {v, c, x}) (hT₂ : T₂ = {v, w, c})
      (hT₃ : T₃ = {v, w, d}) (hT₄ : T₄ = {w, d, x})
  | case3 (v w c d x z : V)
      (hvw : v ≠ w) (hvc : v ≠ c) (hvd : v ≠ d) (hvx : v ≠ x) (hvz : v ≠ z)
      (hwc : w ≠ c) (hwd : w ≠ d) (hwx : w ≠ x) (hwz : w ≠ z)
      (hcd : c ≠ d) (hcx : c ≠ x) (hcz : c ≠ z)
      (hdx : d ≠ x) (hdz : d ≠ z) (hxz : x ≠ z)
      (hT₁ : T₁ = {v, c, x}) (hT₂ : T₂ = {v, w, c})
      (hT₃ : T₃ = {v, w, d}) (hT₄ : T₄ = {v, d, z})


 def fourFaceBase {T₁ T₂ T₃ T₄ : Finset V} (fc : FourFaceCase V T₁ T₂ T₃ T₄) :
    Finset (Sym2 V) :=
  match fc with
  | .case1 v w c d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => {s(v, c), s(w, d)}
  | .case2 v w c d x _ _ _ _ _ _ _ _ _ _ _ _ _ _ => {s(v, c), s(v, x), s(c, x), s(w, d)}
  | .case3 v _ c d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => {s(v, c), s(v, d)}

 def fourFaceExtra {T₁ T₂ T₃ T₄ : Finset V} (fc : FourFaceCase V T₁ T₂ T₃ T₄) :
    Finset (Sym2 V) :=
  match fc with
  | .case1 v w _ _ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => {s(x, w), s(v, z)}
  | .case2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∅
  | .case3 _ w _ _ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => {s(x, w), s(w, z), s(x, z)}


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


/-- `LexTriple` specialization of `(k, a)`-maximality. -/
theorem LexTriple.max_A_of_O {G : SimpleGraph V} (lt : LexTriple G)
    {O' A' : Finset (Finset V)} (hO' : IsTrianglePacking G O') (hO'c : O'.card = lt.O.card)
    (hA' : IsTrianglePacking G A') (hA'b : ∀ T ∈ A', blueCount O' T = 1) :
    A'.card ≤ lt.A.card :=
  lt.max_A O' A' ∅ ⟨hO', hA', hA'b, isTrianglePacking_empty _⟩ hO'c


/-- Exchange every paired root `R ∈ S` with its outer page `outerPageOf O A R` in `O`. -/
noncomputable def swapO (O A S : Finset (Finset V)) : Finset (Finset V) :=
  (O \ S) ∪ S.image (outerPageOf O A)

/-- Exchange every outer page `outerPageOf O A R` (`R ∈ S`) with its paired root `R` in `A`. -/
noncomputable def swapA (O A S : Finset (Finset V)) : Finset (Finset V) :=
  (A \ S.image (outerPageOf O A)) ∪ S


theorem swapA_pack {G : SimpleGraph V} {O A S : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A) (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hS : S ⊆ pairedRoots O A) :
    IsTrianglePacking G (swapA O A S) := by
  have h1 : IsTrianglePacking G (A \ S.image (outerPageOf O A)) := hA.subset Finset.sdiff_subset
  have h2 : IsTrianglePacking G S := hO.subset (hS.trans (pairedRoots_subset O A))
  refine h1.union h2 ?_
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨T₁, hT₁, heT₁⟩ := mem_packEdges_iff.mp he1
  obtain ⟨R₂, hR₂S, heR₂⟩ := mem_packEdges_iff.mp he2
  rw [Finset.mem_sdiff] at hT₁
  have hEq := outerPageOf_eq_of_mem hO hO_max hA hAb (pairedRoots_subset O A (hS hR₂S))
    hT₁.1 (fun hd => Finset.disjoint_left.mp hd heT₁ heR₂)
  exact hT₁.2 (hEq ▸ Finset.mem_image_of_mem (outerPageOf O A) hR₂S)


/-- The red bases of all 1-red sources in `Qs` relative to `O`. -/
def selectedBases (O Qs : Finset (Finset V)) : Finset (Sym2 V) :=
  Qs.biUnion (fun q => triEdges q \ packEdges O)

/-- The base initial edge set `E0 = E(O) ∪ E(A) ∪ selectedBases O Qs`. -/
def E0 (O A Qs : Finset (Finset V)) : Finset (Sym2 V) :=
  packEdges O ∪ packEdges A ∪ selectedBases O Qs

/-- Present opposite edges of positions lying outside `E0`. -/
noncomputable def Phi (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (O A Qs : Finset (Finset V)) : Finset (Sym2 V) :=
  ((pairedRoots O A).biUnion (fun R => oppositeEdgeSet R (outerPageOf O A R))).filter
    (fun e => e ∈ G.edgeFinset ∧ e ∉ E0 O A Qs)

/-- The initial edge set `E_init = E0 ∪ Phi`. -/
noncomputable def E_init (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (O A Qs : Finset (Finset V)) : Finset (Sym2 V) :=
  E0 O A Qs ∪ Phi G O A Qs

/-- All spines `E(O) ∩ E(A)` of paired positions. -/
noncomputable def allSpines (O A : Finset (Finset V)) : Finset (Sym2 V) :=
  (pairedRoots O A).biUnion (fun R => spineEdgeSet O A R)

/-- For each `e ∈ Phi`, designate one paired root whose opposite edge is `e`. -/
noncomputable def designatedPosOf (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (O A Qs : Finset (Finset V)) (e : Sym2 V) : Finset V :=
  by
    classical
    let _ := (G, Qs)
    exact if h : ∃ R ∈ pairedRoots O A, e ∈ oppositeEdgeSet R (outerPageOf O A R)
      then Classical.choose h else ∅

/-- The set of designated positions (one per distinct edge in `Phi`). -/
noncomputable def designatedPositions (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (O A Qs : Finset (Finset V)) : Finset (Finset V) :=
  (Phi G O A Qs).image (designatedPosOf G O A Qs)

/-- Ordinary (non-designated) positions. -/
noncomputable def ordinaryPositions (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (O A Qs : Finset (Finset V)) : Finset (Finset V) :=
  pairedRoots O A \ designatedPositions G O A Qs

/-- Spines of ordinary (non-designated) positions. -/
noncomputable def unmarkedSpines (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (O A Qs : Finset (Finset V)) : Finset (Sym2 V) :=
  (ordinaryPositions G O A Qs).biUnion (fun R => spineEdgeSet O A R)

/-- Explicit initial two-coloring rules: every edge of `E_init` when noncrossing,
plus every unmarked spine when crossing. -/
noncomputable def initRules (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (O A Qs : Finset (Finset V)) : List (ColorRule V) :=
  (E_init G O A Qs).toList.map (fun e => ⟨e, fun c => !isCross c e⟩) ++
  (unmarkedSpines G O A Qs).toList.map (fun e => ⟨e, fun c => isCross c e⟩)

theorem card_selectedBases {G : SimpleGraph V} {O Qs : Finset (Finset V)}
    (hQ : IsTrianglePacking G Qs) (hQr : ∀ q ∈ Qs, redCount O q = 1) :
    (selectedBases O Qs).card = Qs.card := by
  have hpw : Set.PairwiseDisjoint (Qs : Set (Finset V)) (fun q => triEdges q \ packEdges O) := by
    intro q₁ h1 q₂ h2 hne
    exact (hQ.2 h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
  rw [selectedBases, Finset.card_biUnion hpw]
  have hsum : ∑ q ∈ Qs, (triEdges q \ packEdges O).card = ∑ _q ∈ Qs, 1 :=
    Finset.sum_congr rfl (fun q hq => hQr q hq)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]


theorem designatedPosOf_spec [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)} {e : Sym2 V} (he : e ∈ Phi G O A Qs) :
    designatedPosOf G O A Qs e ∈ pairedRoots O A ∧
    e ∈ oppositeEdgeSet (designatedPosOf G O A Qs e) (outerPageOf O A (designatedPosOf G O A Qs e)) := by
  classical
  have hmem := (Finset.mem_filter.mp he).1
  obtain ⟨R, hRp, heR⟩ := Finset.mem_biUnion.mp hmem
  have hex : ∃ R ∈ pairedRoots O A, e ∈ oppositeEdgeSet R (outerPageOf O A R) := ⟨R, hRp, heR⟩
  simpa only [designatedPosOf, hex, ↓reduceDIte] using Classical.choose_spec hex


theorem designatedPositions_subset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)} :
    designatedPositions G O A Qs ⊆ pairedRoots O A := by
  intro R hR
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hR
  exact (designatedPosOf_spec he).1


theorem E_init_subset_edgeFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hA : IsTrianglePacking G A)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs) :
    E_init G O A Qs ⊆ G.edgeFinset := by
  intro e he
  rw [E_init, Finset.mem_union] at he
  rcases he with he0 | hePhi
  · rw [E0, Finset.mem_union, Finset.mem_union] at he0
    rcases he0 with (heO | heA) | heB
    · exact hO.packEdges_subset_edgeFinset heO
    · exact hA.packEdges_subset_edgeFinset heA
    · obtain ⟨q, hq, heq⟩ := Finset.mem_biUnion.mp heB
      exact (isTrianglePacking_deleteEdges_iff.mp hQ).1.packEdges_subset_edgeFinset
        (mem_packEdges_iff.mpr ⟨q, hq, (Finset.mem_sdiff.mp heq).1⟩)
  · exact (Finset.mem_filter.mp hePhi).2.1

omit [DecidableEq V] in
theorem not_isDiag_of_mem_edgeFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)


theorem E_init_subset_firedEdges_initRules_allFalse [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (O A Qs : Finset (Finset V)) :
    E_init G O A Qs ⊆ firedEdges (initRules G O A Qs) (fun _ => false) := by
  intro e he
  refine mem_firedEdges_iff.mpr ⟨⟨e, fun c => !isCross c e⟩, ?_, by simp, rfl⟩
  rw [initRules, List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩)

theorem card_firedEdges_initRules_allFalse_ge [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {O A Qs : Finset (Finset V)} (hO : IsTrianglePacking G O) :
    3 * O.card ≤ (E_init G O A Qs).card ∧
    (E_init G O A Qs).card ≤ (firedEdges (initRules G O A Qs) (fun _ => false)).card := by
  have hsub : packEdges O ⊆ E_init G O A Qs :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  refine ⟨?_, Finset.card_le_card (E_init_subset_firedEdges_initRules_allFalse O A Qs)⟩
  rw [← card_packEdges_of_packing hO]
  exact Finset.card_le_card hsub

theorem initRules_covers_sub_E_init [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (O A Qs : Finset (Finset V)) {T : Finset V} (hT : T.card = 3)
    (hsub : triEdges T ⊆ E_init G O A Qs) (c : V → Bool) :
    ¬ Disjoint (triEdges T) (firedEdges (initRules G O A Qs) c) := by
  obtain ⟨e, heT, hnc⟩ := exists_noncross_edge_of_tri hT c
  intro hdisj
  apply Finset.disjoint_left.mp hdisj heT
  refine mem_firedEdges_iff.mpr ⟨⟨e, fun c => !isCross c e⟩, ?_, by simp [hnc], rfl⟩
  rw [initRules, List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (hsub heT), rfl⟩)


/-- `F` is a free page of source `q` relative to `(G, O, A, P)`:
`F` is a triangle in `H = G - E(A)` sharing the unique red base of `q` whose
two other edges (sides) are blue (`∈ packEdges O`) and unoccupied (`∉ packEdges (A ∪ P)`). -/
def IsFreePageA (G : SimpleGraph V) (O A P : Finset (Finset V)) (q F : Finset V) : Prop :=
  (G.deleteEdges (packEdges A : Set (Sym2 V))).IsNClique 3 F ∧
  ∃ e ∈ triEdges q, e ∉ packEdges O ∧ e ∈ triEdges F ∧
    ∀ e' ∈ triEdges F, e' ≠ e → e' ∈ packEdges O ∧ e' ∉ packEdges (A ∪ P)

/-- Whether source `q` admits at least one free page. -/
def hasFreePage (G : SimpleGraph V) (O A P : Finset (Finset V)) (q : Finset V) : Prop :=
  ∃ F : Finset V, IsFreePageA G O A P q F


/-- Sources in `Q O P` with zero free pages. -/
noncomputable def zeroFreePageSources (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (O A P : Finset (Finset V)) : Finset (Finset V) :=
  by
    classical
    exact (Q O P).filter (fun q => ¬ hasFreePage G O A P q)

@[simp]
theorem mem_zeroFreePageSources_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A P : Finset (Finset V)} {q : Finset V} :
    q ∈ zeroFreePageSources G O A P ↔ q ∈ Q O P ∧ ¬ hasFreePage G O A P q := by
  classical
  simp [zeroFreePageSources]

/-- The two blue gates of a source `q`. -/
def sourceGatesA (O : Finset (Finset V)) (q : Finset V) : Finset (Sym2 V) :=
  triEdges q ∩ packEdges O

/-- Rules of weight 8 per zero-free-page source: take both blue gates whenever crossing. -/
noncomputable def zeroFreePageGateRules (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (O A P : Finset (Finset V)) : List (ColorRule V) :=
  ((zeroFreePageSources G O A P).toList.map (fun q =>
    (sourceGatesA O q).toList.map (fun g => ⟨g, fun c => isCross c g⟩))).flatten


/-- Boundary triangle predicate (Appendix A line 614):
a triangle `T` of `G` outside `H` using a red outer gate `g ∈ packEdges A \ packEdges O`,
a blue edge `e` on an unpaired root (not a gate of a 0-free-page source), and a red edge
`rho ∉ E_init`. -/
def IsBoundaryTri [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (O A P : Finset (Finset V)) (T : Finset V) : Prop :=
  G.IsNClique 3 T ∧
  ∃ g e rho : Sym2 V,
    triEdges T = {g, e, rho} ∧
    g ∈ packEdges A \ packEdges O ∧
    (∃ R_u ∈ unpairedRoots O A, e ∈ triEdges R_u) ∧
    (∀ q ∈ Q O P, ¬ hasFreePage G O A P q → e ∉ triEdges q) ∧
    rho ∉ E_init G O A (Q O P)


end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds


