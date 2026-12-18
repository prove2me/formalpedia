-- Prove2me | Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
-- name    : TuzaBelowEightThirds_TuzaAppendixA_part2
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T11:01:27.57259+00:00
-- url     : https://prove2.me/theorems/7074cdc5-0c48-5aae-902b-a5002d1af194
-- title:
--   Boundary groups, common-edge group rules, set-aside triangles, and auxiliary bipartite cover primitives (Appendix A, part 2/2)
-- statement:
--   This module develops the boundary-group classification and bipartite cover infrastructure used to bound the total weight of boundary coloring rules in Appendix A for a lexicographically optimal three-packing $(O, A, P)$ of a finite simple graph $G = (V, E)$.
--
--   - **Boundary-triangle edge structure and grouping:** `IsBoundaryTri.edges_props` verifies that the three edges $(g, e, \rho)$ of a boundary triangle are pairwise distinct, with $e \in E(O) \setminus E(A)$, both $g, e \in E_{\mathrm{init}}$, exactly one blue edge relative to $O$, and complete avoidance of all spines. The map `posOfBoundary` assigns each boundary triangle $T$ to the unique paired root $R$ whose outer page contains its outer gate $g$, and `boundaryGroup` collects all boundary triangles at $R$.
--   - **Common edge and group rules:** `boundary_group_two_gates_same_third` and `boundary_group_common_edge` prove that all boundary triangles at a given position $R$ share a single non-diagonal edge $c_R$ (either a single outer gate, or the edge $xy$ joining the outer apex to a forced common third vertex $y$, since distinct third vertices would allow enlarging $|A|$). Accordingly, `boundaryGroupRule` defines a single weight-4 rule selecting $c_R$ when crossing if $c_R \in E_{\mathrm{init}}$ and when noncrossing otherwise.
--   - **Boundary sources and set-aside triangles:** `boundarySource` selects the source in $Q(O, P)$ met by a boundary triangle $T$; `IsSetAsideBoundary` and `setAsideBoundaries` isolate boundary triangles at untouched paired roots whose boundary source is a link.
--   - **Auxiliary bipartite relation and rule lists:** `auxBipRel` relates an untouched paired root $R$ to an outside-$E_{\mathrm{init}}$ red edge $\rho$ whenever some non-link boundary triangle at $R$ contains $\rho$. From a bipartite vertex cover $(C_L, C_R)$, `ordinaryBoundaryRules` builds the weight-4 group and noncrossing rules covering all non-excluded boundary triangles, while `singleBoundaryRule` defines the weight-2 rule for a single boundary triangle $T = \{g, e, \rho\}$ that selects $\rho$ only when both $g$ and $e$ cross.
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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


/-- Uniqueness of the three edges `(g, e, rho)` of a boundary triangle. -/
theorem IsBoundaryTri.edges_props [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A P : Finset (Finset V)} {T : Finset V}
    (hT : IsBoundaryTri G O A P T) :
    ∃ g e rho : Sym2 V,
      triEdges T = {g, e, rho} ∧
      g ≠ e ∧ g ≠ rho ∧ e ≠ rho ∧
      g ∈ packEdges A \ packEdges O ∧
      (∃ R_u ∈ unpairedRoots O A, e ∈ triEdges R_u) ∧
      (∀ q ∈ Q O P, ¬ hasFreePage G O A P q → e ∉ triEdges q) ∧
      rho ∉ E_init G O A (Q O P) ∧
      e ∈ packEdges O ∧ e ∉ packEdges A ∧
      g ∈ E_init G O A (Q O P) ∧ e ∈ E_init G O A (Q O P) ∧
      blueCount O T = 1 ∧
      Disjoint (triEdges T) (allSpines O A) := by
  obtain ⟨hTG, g, e, rho, hET, hg, ⟨R_u, hRu, heRu⟩, hno0, hrho⟩ := hT
  have heO : e ∈ packEdges O := mem_packEdges_iff.mpr ⟨R_u, unpairedRoots_subset O A hRu, heRu⟩
  have heNotA : e ∉ packEdges A :=
    Finset.disjoint_left.mp (mem_unpairedRoots_iff.mp hRu).2 heRu
  have hgA : g ∈ packEdges A := (Finset.mem_sdiff.mp hg).1
  have hgNotO : g ∉ packEdges O := (Finset.mem_sdiff.mp hg).2
  have hgEinit : g ∈ E_init G O A (Q O P) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hgA))
  have heEinit : e ∈ E_init G O A (Q O P) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ heO))
  have hge : g ≠ e := fun h => hgNotO (h ▸ heO)
  have hgr : g ≠ rho := fun h => hrho (h ▸ hgEinit)
  have her : e ≠ rho := fun h => hrho (h ▸ heEinit)
  have hrhoNotO : rho ∉ packEdges O := fun h =>
    hrho (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hblue : blueCount O T = 1 := by
    have hEq : triEdges T ∩ packEdges O = {e} := by
      ext x
      rw [hET]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxO⟩
        · exact (hgNotO hxO).elim
        · rfl
        · exact (hrhoNotO hxO).elim
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), heO⟩
    unfold blueCount
    rw [hEq, Finset.card_singleton]
  have hsp : Disjoint (triEdges T) (allSpines O A) := by
    rw [hET, Finset.disjoint_left]
    intro x hx hxs
    obtain ⟨R, _, hxR⟩ := Finset.mem_biUnion.mp hxs
    have hxA : x ∈ packEdges A := by
      -- wait: hxR ∈ spineEdgeSet O A R = triEdges R ∩ triEdges (outerPageOf O A R)
      obtain ⟨_, hxAR⟩ := Finset.mem_inter.mp hxR
      -- outerPageOf O A R ∈ A since R ∈ pairedRoots O A
      -- Actually let's extract hRp from Finset.mem_biUnion
      exact (by
        obtain ⟨R', hR'p, hxR'⟩ := Finset.mem_biUnion.mp hxs
        exact mem_packEdges_iff.mpr ⟨_, outerPageOf_mem hR'p, (Finset.mem_inter.mp hxR').2⟩)
    have hxO : x ∈ packEdges O := by
      obtain ⟨R', hR'p, hxR'⟩ := Finset.mem_biUnion.mp hxs
      exact mem_packEdges_iff.mpr ⟨R', pairedRoots_subset O A hR'p, (Finset.mem_inter.mp hxR').1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hgNotO hxO
    · exact heNotA hxA
    · exact hrhoNotO hxO
  exact ⟨g, e, rho, hET, hge, hgr, her, hg, ⟨R_u, hRu, heRu⟩, hno0, hrho,
    heO, heNotA, hgEinit, heEinit, hblue, hsp⟩


/-- The paired root (position) of a boundary triangle `T` (unique `R ∈ pairedRoots O A`
whose outer page contains the outer gate of `T`). -/
noncomputable def posOfBoundary (O A : Finset (Finset V)) (T : Finset V) : Finset V :=
  by
    classical
    exact if h : ∃ R ∈ pairedRoots O A, ¬ Disjoint (triEdges T) (triEdges (outerPageOf O A R))
      then Classical.choose h else ∅

theorem posOfBoundary_spec [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hT : IsBoundaryTri G lt.O lt.A lt.P T) :
    posOfBoundary lt.O lt.A T ∈ pairedRoots lt.O lt.A ∧
    ¬ Disjoint (triEdges T) (triEdges (outerPageOf lt.O lt.A (posOfBoundary lt.O lt.A T))) ∧
    ∀ R ∈ pairedRoots lt.O lt.A,
      ¬ Disjoint (triEdges T) (triEdges (outerPageOf lt.O lt.A R)) →
      R = posOfBoundary lt.O lt.A T := by
  classical
  obtain ⟨g, e, rho, hET, _, _, _, hg, _, _, hrho, _, heNotA, _, _, _, _⟩ := hT.edges_props
  have hgA : g ∈ packEdges lt.A := (Finset.mem_sdiff.mp hg).1
  obtain ⟨A_g, hAgA, hgAg⟩ := mem_packEdges_iff.mp hgA
  have hRg_spec := rootOfOuter_mem_and_meets lt.valid.O_pack lt.valid.A_one_blue hAgA
  have hARg : outerPageOf lt.O lt.A (rootOfOuter lt.O lt.A A_g) = A_g :=
    outerPageOf_rootOfOuter lt.valid.O_pack (fun _ h => lt.card_le_O_card h)
      lt.valid.A_pack lt.valid.A_one_blue hAgA
  have hrhoNotA : rho ∉ packEdges lt.A := fun h =>
    hrho (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hex : ∃ R ∈ pairedRoots lt.O lt.A, ¬ Disjoint (triEdges T) (triEdges (outerPageOf lt.O lt.A R)) :=
    ⟨rootOfOuter lt.O lt.A A_g, hRg_spec.1,
      fun hd => Finset.disjoint_left.mp hd (hET ▸ by simp) (hARg.symm ▸ hgAg)⟩
  have hspec := Classical.choose_spec hex
  have hEq : posOfBoundary lt.O lt.A T = Classical.choose hex := by
    simp only [posOfBoundary, hex, ↓reduceDIte]
  rw [hEq]
  refine ⟨hspec.1, hspec.2, ?_⟩
  intro R hRp hmR
  rw [Finset.not_disjoint_iff] at hmR
  obtain ⟨x, hxT, hxAR⟩ := hmR
  have hxA : x ∈ packEdges lt.A := mem_packEdges_iff.mpr ⟨_, outerPageOf_mem hRp, hxAR⟩
  have hxg : x = g := by
    rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl
    · rfl
    · exact (heNotA hxA).elim
    · exact (hrhoNotA hxA).elim
  subst x
  have hAR_eq : outerPageOf lt.O lt.A R = A_g :=
    owner_eq_of_mem_triEdges lt.valid.A_pack (outerPageOf_mem hRp) hAgA hxAR hgAg
  have hm0 := hspec.2
  rw [Finset.not_disjoint_iff] at hm0
  obtain ⟨y, hyT, hyAR0⟩ := hm0
  have hyA : y ∈ packEdges lt.A := mem_packEdges_iff.mpr ⟨_, outerPageOf_mem hspec.1, hyAR0⟩
  have hyg : y = g := by
    rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyT
    rcases hyT with rfl | rfl | rfl
    · rfl
    · exact (heNotA hyA).elim
    · exact (hrhoNotA hyA).elim
  subst y
  have hAR0_eq : outerPageOf lt.O lt.A (Classical.choose hex) = A_g :=
    owner_eq_of_mem_triEdges lt.valid.A_pack (outerPageOf_mem hspec.1) hAgA hyAR0 hgAg
  exact outerPageOf_inj lt.valid.O_pack lt.valid.A_one_blue hRp hspec.1 (hAR_eq.trans hAR0_eq.symm)

/-- The finset of boundary triangles grouped at paired root `R`. -/
noncomputable def boundaryGroup (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (O A P : Finset (Finset V)) (R : Finset V) : Finset (Finset V) :=
  by
    classical
    exact (triFinset G).filter (fun T => IsBoundaryTri G O A P T ∧ posOfBoundary O A T = R)

@[simp]
theorem mem_boundaryGroup_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A P : Finset (Finset V)} {R T : Finset V} :
    T ∈ boundaryGroup G O A P R ↔ IsBoundaryTri G O A P T ∧ posOfBoundary O A T = R := by
  classical
  simp only [boundaryGroup, Finset.mem_filter, mem_triFinset_iff, and_iff_right_iff_imp]
  intro h
  exact h.1.1


/-- If two boundary triangles in the boundary group of `R` (with `R = {u, v, z}`
and `outerPageOf O A R = {u, v, x}`) use the two distinct outer gates `s(u, x)`
and `s(v, x)`, then they share the same third vertex `y`. -/
theorem boundary_group_two_gates_same_third [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R : Finset V} (hR : R ∈ pairedRoots lt.O lt.A)
    {u v x : V} (huv : u ≠ v)
    (hinter : triEdges R ∩ triEdges (outerPageOf lt.O lt.A R) = {s(u, v)})
    {S₁ S₂ : Finset V}
    (hS₁ : S₁ ∈ boundaryGroup G lt.O lt.A lt.P R)
    (hS₂ : S₂ ∈ boundaryGroup G lt.O lt.A lt.P R)
    (h1u : s(u, x) ∈ triEdges S₁) (h2v : s(v, x) ∈ triEdges S₂) :
    ∃ y : V, y ≠ u ∧ y ≠ v ∧ y ≠ x ∧ S₁ = {u, x, y} ∧ S₂ = {v, x, y} := by
  let A_R := outerPageOf lt.O lt.A R
  have hAR : A_R ∈ lt.A := outerPageOf_mem hR
  have ⟨hS₁b, hS₁p⟩ := mem_boundaryGroup_iff.mp hS₁
  have ⟨hS₂b, hS₂p⟩ := mem_boundaryGroup_iff.mp hS₂
  obtain ⟨y₁, _, huy₁, hxy₁, hS₁eq, hE₁eq⟩ :=
    tri_destruct_of_mem_triEdges hS₁b.1.card_eq h1u
  obtain ⟨y₂, _, hvy₂, hxy₂, hS₂eq, hE₂eq⟩ :=
    tri_destruct_of_mem_triEdges hS₂b.1.card_eq h2v
  have hy₁v : y₁ ≠ v := by
    intro h; subst h
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsp1⟩ := hS₁b.edges_props
    apply Finset.disjoint_left.mp hsp1
      (by rw [hS₁eq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huv⟩)
    refine Finset.mem_biUnion.mpr ⟨R, hR, ?_⟩
    rw [spineEdgeSet, hinter]; exact Finset.mem_singleton_self _
  have hy₂u : y₂ ≠ u := by
    intro h; subst h
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsp2⟩ := hS₂b.edges_props
    apply Finset.disjoint_left.mp hsp2
      (by rw [hS₂eq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huv.symm⟩)
    refine Finset.mem_biUnion.mpr ⟨R, hR, ?_⟩
    rw [spineEdgeSet, hinter, Sym2.eq_swap]; exact Finset.mem_singleton_self _
  by_cases hy : y₁ = y₂
  · subst hy
    exact ⟨y₁, huy₁.symm, hy₁v, hxy₁.symm, hS₁eq, hS₂eq⟩
  · exfalso
    have hd12 : Disjoint (triEdges S₁) (triEdges S₂) := by
      rw [hE₁eq, hE₂eq, Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h | h <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all)
    have hdisj_erase : ∀ S, IsBoundaryTri G lt.O lt.A lt.P S →
        posOfBoundary lt.O lt.A S = R → Disjoint (triEdges S) (packEdges (lt.A.erase A_R)) := by
      intro S hSb hSp
      rw [Finset.disjoint_left]
      intro e heS heAe
      obtain ⟨A', hA'mem, heA'⟩ := mem_packEdges_iff.mp heAe
      rw [Finset.mem_erase] at hA'mem
      have ⟨R', hR'p, hEqR'⟩ : ∃ R' ∈ pairedRoots lt.O lt.A, outerPageOf lt.O lt.A R' = A' :=
        ⟨rootOfOuter lt.O lt.A A',
          (rootOfOuter_mem_and_meets lt.valid.O_pack lt.valid.A_one_blue hA'mem.2).1,
          outerPageOf_rootOfOuter lt.valid.O_pack (fun _ h => lt.card_le_O_card h)
            lt.valid.A_pack lt.valid.A_one_blue hA'mem.2⟩
      have hEq := (posOfBoundary_spec lt hSb).2.2 R' hR'p
        (fun hd => Finset.disjoint_left.mp hd heS (hEqR'.symm ▸ heA'))
      rw [hSp] at hEq
      exact hA'mem.1 (hEqR'.symm.trans (hEq ▸ rfl))
    have hd1A : Disjoint (triEdges S₁) (packEdges (lt.A.erase A_R)) := hdisj_erase S₁ hS₁b hS₁p
    have hd2A : Disjoint (triEdges S₂) (packEdges (lt.A.erase A_R)) := hdisj_erase S₂ hS₂b hS₂p
    have hA1 : IsTrianglePacking G (insert S₂ (lt.A.erase A_R)) :=
      (lt.valid.A_pack.subset (Finset.erase_subset A_R lt.A)).insert hS₂b.1 hd2A
    have hd1_A1 : Disjoint (triEdges S₁) (packEdges (insert S₂ (lt.A.erase A_R))) := by
      rw [packEdges_insert, Finset.disjoint_union_right]
      exact ⟨hd12, hd1A⟩
    have hA2 : IsTrianglePacking G (insert S₁ (insert S₂ (lt.A.erase A_R))) :=
      hA1.insert hS₁b.1 hd1_A1
    have hA2_blue : ∀ T ∈ insert S₁ (insert S₂ (lt.A.erase A_R)), blueCount lt.O T = 1 := by
      intro T hT
      simp only [Finset.mem_insert] at hT
      rcases hT with rfl | rfl | hTe
      · exact (hS₁b.edges_props).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact (hS₂b.edges_props).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact lt.valid.A_one_blue T (Finset.mem_of_mem_erase hTe)
    have hn2 : S₂ ∉ lt.A.erase A_R := notMem_of_disjoint_packEdges hS₂b.1.card_eq hd2A
    have hn1 : S₁ ∉ insert S₂ (lt.A.erase A_R) := notMem_of_disjoint_packEdges hS₁b.1.card_eq hd1_A1
    have hApos : 1 ≤ lt.A.card := Finset.card_pos.mpr ⟨A_R, hAR⟩
    have hle := lt.max_A_of_O lt.valid.O_pack rfl hA2 hA2_blue
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_erase_of_mem hAR] at hle
    omega

/-- Every boundary group at a paired root `R` shares a single common
edge `c_R` (Appendix A line 616). -/
theorem boundary_group_common_edge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R : Finset V} (hR : R ∈ pairedRoots lt.O lt.A) :
    ∃ c_R : Sym2 V, ¬ c_R.IsDiag ∧
      ∀ T ∈ boundaryGroup G lt.O lt.A lt.P R, c_R ∈ triEdges T := by
  let A_R := outerPageOf lt.O lt.A R
  have hAR : A_R ∈ lt.A := outerPageOf_mem hR
  obtain ⟨u, v, z, x, huv, huz, hvz, hux, hvx, hzx, hReq, hAReq, hinter⟩ :=
    two_tris_sharing_edge_destruct
      (lt.valid.O_pack.1 R (pairedRoots_subset lt.O lt.A hR)).card_eq
      (lt.valid.A_pack.1 A_R hAR).card_eq
      (outerPageOf_ne_root lt.valid.O_pack lt.valid.A_one_blue hR).symm
      (fun hd => outerPageOf_meets hR hd.symm)
  have hgate_of_mem : ∀ T ∈ boundaryGroup G lt.O lt.A lt.P R,
      s(u, x) ∈ triEdges T ∨ s(v, x) ∈ triEdges T := by
    intro T hT
    have ⟨hTb, hTpos⟩ := mem_boundaryGroup_iff.mp hT
    have ⟨_, hTmeets, _⟩ := posOfBoundary_spec lt hTb
    rw [hTpos] at hTmeets
    rw [Finset.not_disjoint_iff] at hTmeets
    obtain ⟨g, hgT, hgAR⟩ := hTmeets
    have hsp := hTb.edges_props
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTsp⟩ := hsp
    have hg_not_sp : g ≠ s(u, v) := by
      intro hEq; subst hEq
      apply Finset.disjoint_left.mp hTsp hgT
      refine Finset.mem_biUnion.mpr ⟨R, hR, ?_⟩
      rw [spineEdgeSet, hinter]
      exact Finset.mem_singleton_self _
    change g ∈ triEdges A_R at hgAR
    rw [hAReq, triEdges_triple huv hux hvx, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hgAR
    rcases hgAR with rfl | rfl | rfl
    · exact (hg_not_sp rfl).elim
    · exact Or.inl hgT
    · exact Or.inr hgT
  by_cases hall_u : ∀ T ∈ boundaryGroup G lt.O lt.A lt.P R, s(u, x) ∈ triEdges T
  · exact ⟨s(u, x), by simpa [Sym2.mk_isDiag_iff] using hux, hall_u⟩
  · by_cases hall_v : ∀ T ∈ boundaryGroup G lt.O lt.A lt.P R, s(v, x) ∈ triEdges T
    · exact ⟨s(v, x), by simpa [Sym2.mk_isDiag_iff] using hvx, hall_v⟩
    · push Not at hall_u hall_v
      obtain ⟨T₂, hT₂g, hT₂_nou⟩ := hall_u
      obtain ⟨T₁, hT₁g, hT₁_nov⟩ := hall_v
      have hT₁_u : s(u, x) ∈ triEdges T₁ := (hgate_of_mem T₁ hT₁g).resolve_right hT₁_nov
      have hT₂_v : s(v, x) ∈ triEdges T₂ := (hgate_of_mem T₂ hT₂g).resolve_left hT₂_nou
      obtain ⟨y, hyu, hyv, hyx, hT₁eq, hT₂eq⟩ :=
        boundary_group_two_gates_same_third lt hR huv hinter
          hT₁g hT₂g hT₁_u hT₂_v
      refine ⟨s(x, y), by simpa [Sym2.mk_isDiag_iff] using hyx.symm, ?_⟩
      intro T hTg
      rcases hgate_of_mem T hTg with hTu | hTv
      · obtain ⟨y', hy'u, _, hy'x, hTeq, hT₂eq'⟩ :=
          boundary_group_two_gates_same_third lt hR huv hinter
            hTg hT₂g hTu hT₂_v
        have hy_eq : y' = y := by
          have hy'mem : y' ∈ ({v, x, y} : Finset V) := by rw [← hT₂eq, hT₂eq']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'mem
          rcases hy'mem with rfl | rfl | rfl
          · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hspT⟩ :=
              (mem_boundaryGroup_iff.mp hTg).1.edges_props
            exfalso
            apply Finset.disjoint_left.mp hspT
              (by rw [hTeq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huv⟩)
            refine Finset.mem_biUnion.mpr ⟨R, hR, ?_⟩
            rw [spineEdgeSet, hinter]; exact Finset.mem_singleton_self _
          · exact (hy'x rfl).elim
          · rfl
        rw [hTeq, hy_eq]
        exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hyx.symm⟩
      · obtain ⟨y', _, hy'v, hy'x, hT₁eq', hTeq⟩ :=
          boundary_group_two_gates_same_third lt hR huv hinter
            hT₁g hTg hT₁_u hTv
        have hy_eq : y' = y := by
          have hy'mem : y' ∈ ({u, x, y} : Finset V) := by rw [← hT₁eq, hT₁eq']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'mem
          rcases hy'mem with rfl | rfl | rfl
          · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hspT⟩ :=
              (mem_boundaryGroup_iff.mp hTg).1.edges_props
            exfalso
            apply Finset.disjoint_left.mp hspT
              (by rw [hTeq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huv.symm⟩)
            refine Finset.mem_biUnion.mpr ⟨R, hR, ?_⟩
            rw [spineEdgeSet, hinter, Sym2.eq_swap]; exact Finset.mem_singleton_self _
          · exact (hy'x rfl).elim
          · rfl
        rw [hTeq, hy_eq]
        exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hyx.symm⟩

/-- The single weight-4 group rule for the boundary group at `R`:
selects `c_R` when crossing if `c_R ∈ E_init`, and when noncrossing otherwise. -/
noncomputable def boundaryGroupRule [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R : Finset V} (hR : R ∈ pairedRoots lt.O lt.A) : ColorRule V :=
  let c_R := Classical.choose (boundary_group_common_edge lt hR)
  ⟨c_R, fun c => if c_R ∈ E_init G lt.O lt.A (Q lt.O lt.P) then isCross c c_R else !isCross c c_R⟩


end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]

/-- The unique source in `Q O P` met by boundary triangle `T` (or `∅` if none). -/
noncomputable def boundarySource (O P : Finset (Finset V)) (T : Finset V) : Finset V :=
  by
    classical
    exact if h : ∃ q ∈ Q O P, ¬ Disjoint (triEdges T) (triEdges q) then Classical.choose h else ∅

theorem triEdges_source_subset_E_init [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)} {q : Finset V} (hq : q ∈ Qs) :
    triEdges q ⊆ E_init G O A Qs := by
  intro e heq
  by_cases heO : e ∈ packEdges O
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ heO))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_sdiff.mpr ⟨heq, heO⟩⟩))


/-- Set-aside boundary triangle: a boundary triangle at an untouched paired root
whose associated source is a link. -/
def IsSetAsideBoundary [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (O A P : Finset (Finset V)) (T : Finset V) : Prop :=
  IsBoundaryTri G O A P T ∧
  posOfBoundary O A T ∈ untouchedPairedRoots O A (Q O P) ∧
  boundarySource O P T ∈ links O A (Q O P)

/-- The finset of all set-aside boundary triangles. -/
noncomputable def setAsideBoundaries [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (O A P : Finset (Finset V)) : Finset (Finset V) :=
  by
    classical
    exact (triFinset G).filter (IsSetAsideBoundary G O A P)

@[simp]
theorem mem_setAsideBoundaries_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A P : Finset (Finset V)} {T : Finset V} :
    T ∈ setAsideBoundaries G O A P ↔ IsSetAsideBoundary G O A P T := by
  classical
  simp only [setAsideBoundaries, Finset.mem_filter, mem_triFinset_iff, and_iff_right_iff_imp]
  exact fun h => h.1.1


/-- Auxiliary bipartite relation (Appendix A line 628): joins an untouched paired
root `R` to an outside-`E_init` red edge `rho` whenever there exists a non-link
boundary triangle at `R` containing `rho`. -/
def auxBipRel [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (O A P : Finset (Finset V)) (R : Finset V) (rho : Sym2 V) : Prop :=
  R ∈ untouchedPairedRoots O A (Q O P) ∧
  ∃ T ∈ triFinset G,
    IsBoundaryTri G O A P T ∧
    posOfBoundary O A T = R ∧
    rho ∈ triEdges T ∧
    rho ∉ E_init G O A (Q O P) ∧
    boundarySource O P T ∉ links O A (Q O P)


/-- Explicit list of ordinary boundary rules from a filtered Konig cover `(CL, CR)`:
weight 4 per `R ∈ CL` (group rule), weight 4 per `rho ∈ CR` (noncrossing),
and weight 4 per `R ∈ touchedPairedRoots` (group rule). -/
noncomputable def ordinaryBoundaryRules [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (CL : Finset (Finset V)) (hCL : CL ⊆ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    (CR : Finset (Sym2 V)) : List (ColorRule V) :=
  CL.attach.toList.map (fun R =>
    boundaryGroupRule lt (untouchedPairedRoots_subset _ _ _ (hCL R.2))) ++
  CR.toList.map (fun rho => ⟨rho, fun c => !isCross c rho⟩) ++
  (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).attach.toList.map (fun R =>
    boundaryGroupRule lt (touchedPairedRoots_subset _ _ _ R.2))


/-- Single weight-2 rule for a boundary triangle `T = {g, e, rho}`: selects `rho`
only when both `g` and `e` cross. -/
noncomputable def singleBoundaryRule [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A P : Finset (Finset V)} {T : Finset V} (hT : IsBoundaryTri G O A P T) : ColorRule V :=
  let g := Classical.choose hT.edges_props
  let e := Classical.choose (Classical.choose_spec hT.edges_props)
  let rho := Classical.choose (Classical.choose_spec (Classical.choose_spec hT.edges_props))
  ⟨rho, fun c => isCross c g && isCross c e⟩


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds


