-- Prove2me | Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
-- name    : TuzaBelowEightThirds_TuzaAppendixB_part2
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T11:01:25.45652+00:00
-- url     : https://prove2.me/theorems/0b44f4d8-5a17-50ea-8b61-3e78541a7cc0
-- title:
--   Replacement impossibility on Q, free-page collision taxonomy, and check-triangle predicates (Appendix B, part 2/5)
-- statement:
--   This module establishes the replacement criterion for the source packing $Q$, classifies all possible edge collisions between replacement free pages, and defines check triangles and private sources for Appendix B.
--
--   - **Replacement criterion on $Q$:** `replacement_criterion_Q` proves that no 1-red triangle $J$ in $H = G - E(A)$ avoiding $E(Q \setminus Q_J)$ admits a pairwise edge-disjoint family of replacement free pages for $Q_J$ that all avoid $J$, as this would enlarge $|Q|$.
--   - **Free-page collision taxonomy:** For sources $q_i = \{a_i, b_i, z_i\} \in Q$ meeting a triangle $J \subset H$ on gates $a_i z_i$ while avoiding their red bases, the module proves that $b_i \notin J$, that distinct sources have distinct off-$J$ base vertices $b_1 \ne b_2$, and that a free page $\{a_i, b_i, y_i\}$ avoids $J$ if and only if $y_i \notin J$. The core theorem `freePage_collision_classification` then shows that any shared edge between replacement pages $T(q_1, y_1)$ and $T(q_2, y_2)$ ($y_1, y_2 \notin J$) is either a common-tail collision ($a_1 = a_2$ and $y_1 = y_2$) or a common-head collision ($z_1 = z_2$, $y_1 = b_2$, $y_2 = b_1$, with $a_1 a_2$ blue).
--   - **Check triangles and private sources:** `allSelectedBases` and `zeroFreeGates` collect the selected red bases of $Q$ and blue gates of zero-free-page sources. `IsCheckTri` defines a check triangle as a 1-red triangle $J$ in $H$ disjoint from both sets, `checkSources` collects the sources in $Q$ meeting $J$, and `IsPrivateSource` identifies sources admitting a one-gate check triangle. Structural lemmas establish that check-triangle red witnesses are unoccupied in $K$, intersections with sources lie strictly inside gates, every incident source differs from $J$ and shares at most one edge with $J$, and every incident source has nonempty `freeApices`.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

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
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section SourceDecomposition

variable {V : Type*} [DecidableEq V]


end SourceDecomposition


section ReplacementAndCollisions

variable {V : Type*} [DecidableEq V]


/-- Lemma B.1 (`N = Q`, `J` 1-red): no collision-free replacement avoiding `J` exists. -/
theorem replacement_criterion_Q {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {Q_J : Finset (Finset V)} {J : Finset V} {x : Finset V → V}
    (hQJ : Q_J ⊆ lt.Q) (hJ : lt.H.IsNClique 3 J) (hJred : redCount lt.O J = 1)
    (hJ_disj : Disjoint (triEdges J) (packEdges (lt.Q \ Q_J)))
    (hx_free : ∀ q ∈ Q_J, x q ∈ freeApices lt q)
    (hx_pw : (Q_J : Set (Finset V)).Pairwise
      (fun q₁ q₂ => Disjoint (triEdges (freePageOf lt.O q₁ (x q₁)))
                             (triEdges (freePageOf lt.O q₂ (x q₂)))))
    (hx_J : ∀ q ∈ Q_J, Disjoint (triEdges (freePageOf lt.O q (x q))) (triEdges J)) :
    False := by
  let F := fun q => freePageOf lt.O q (x q)
  let N' := insert J ((lt.Q \ Q_J) ∪ Q_J.image F)
  obtain ⟨hN'_pack, hN'_card, hImg_red⟩ :=
    replacement_packing lt lt.Q_subset_P hQJ hJ hJ_disj hx_free hx_pw hx_J
  have hQN' : Q lt.O N' = N' := by
    ext T
    simp only [mem_Q_iff, and_iff_left_iff_imp]
    intro hT
    simp only [N', Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff] at hT
    rcases hT with rfl | ⟨hTQ, _⟩ | hTimg
    · exact hJred
    · exact (mem_Q_iff.mp hTQ).2
    · exact hImg_red T hTimg
  have hle := lt.max_Q lt.O lt.A N'
    ⟨lt.valid.O_pack, lt.valid.A_pack, lt.valid.A_one_blue, hN'_pack⟩ rfl rfl
  rw [hQN', hN'_card] at hle
  dsimp only [LexTriple.Q] at hle
  omega


/-- If source `q = {a, b, z}` meets triangle `J` on gate `s(a, z)` and avoids
the red base `s(a, b)`, then `b ∉ J`. -/
theorem source_other_base_notMem_of_gate_mem {J : Finset V}
    {a b z : V} (hab : a ≠ b)
    (he_gate : s(a, z) ∈ triEdges J) (he_base : s(a, b) ∉ triEdges J) :
    b ∉ J := by
  intro hbJ
  have haJ : a ∈ J := (mem_triEdges_mk_iff.mp he_gate).1
  exact he_base (mem_triEdges_mk_iff.mpr ⟨haJ, hbJ, hab⟩)

/-- For two distinct sources in `lt.Q` meeting triangle `J` on gates `s(a₁, z₁)`
and `s(a₂, z₂)`, their off-`J` base vertices `b₁, b₂` are distinct. -/
theorem source_other_base_ne_of_distinct_gates {G : SimpleGraph V} {lt : LexTriple G}
    {q₁ q₂ J : Finset V} {a₁ b₁ z₁ a₂ b₂ z₂ : V}
    (hq1 : q₁ ∈ lt.Q) (hq2 : q₂ ∈ lt.Q) (hne : q₁ ≠ q₂)
    (hJcard : J.card = 3)
    (hab1 : a₁ ≠ b₁) (haz1 : a₁ ≠ z₁) (hbz1 : b₁ ≠ z₁)
    (hab2 : a₂ ≠ b₂) (haz2 : a₂ ≠ z₂) (hbz2 : b₂ ≠ z₂)
    (hq1_eq : q₁ = {a₁, b₁, z₁}) (hq2_eq : q₂ = {a₂, b₂, z₂})
    (hg1 : s(a₁, z₁) ∈ triEdges J) (hg2 : s(a₂, z₂) ∈ triEdges J) :
    b₁ ≠ b₂ := by
  intro hbeq
  subst hbeq
  -- Two edges of triangle J must share an endpoint w ∈ {a₁, z₁} ∩ {a₂, z₂}.
  have hsub1 : ({a₁, z₁} : Finset V) ⊆ J := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (mem_triEdges_mk_iff.mp hg1).1
    · exact (mem_triEdges_mk_iff.mp hg1).2.1
  have hsub2 : ({a₂, z₂} : Finset V) ⊆ J := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (mem_triEdges_mk_iff.mp hg2).1
    · exact (mem_triEdges_mk_iff.mp hg2).2.1
  have hcard_inter : 1 ≤ (({a₁, z₁} : Finset V) ∩ {a₂, z₂}).card := by
    have hunion : (({a₁, z₁} : Finset V) ∪ {a₂, z₂}).card ≤ J.card :=
      Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    have hadd := Finset.card_union_add_card_inter ({a₁, z₁} : Finset V) {a₂, z₂}
    rw [Finset.card_pair haz1, Finset.card_pair haz2] at hadd
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (({a₁, z₁} : Finset V) ∩ {a₂, z₂}).card)
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_singleton] at hw
  have hw_q1 : s(w, b₁) ∈ triEdges q₁ := by
    rw [hq1_eq, mem_triEdges_mk_iff]
    rcases hw.1 with rfl | rfl
    · exact ⟨by simp, by simp, hab1⟩
    · exact ⟨by simp, by simp, hbz1.symm⟩
  have hw_q2 : s(w, b₁) ∈ triEdges q₂ := by
    rw [hq2_eq, mem_triEdges_mk_iff]
    rcases hw.2 with rfl | rfl
    · exact ⟨by simp, by simp, hab2⟩
    · exact ⟨by simp, by simp, hbz2.symm⟩
  exact hne (owner_eq_of_mem_triEdges lt.Q_pack_G hq1 hq2 hw_q1 hw_q2)

/-- A free page `{a, b, y}` of source `q = {a, b, z}` (meeting `J` on gate `s(a, z)`
with `b ∉ J`) is edge-disjoint from `J` iff `y ∉ J`. -/
theorem freePage_disjoint_tri_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q J : Finset V} {a b z y : V}
    (hq_eq : q = {a, b, z}) (hbase : sourceBaseSet lt.O q = {s(a, b)})
    (hverts : sourceBaseVerts lt.O q = {a, b}) (hab : a ≠ b)
    (haJ : a ∈ J) (hbJ : b ∉ J) (hy : y ∈ freeApices lt q) :
    Disjoint (triEdges (freePageOf lt.O q y)) (triEdges J) ↔ y ∉ J := by
  obtain ⟨hya, hyb, _, _, hE, _, _, _⟩ := freePage_destruct hq_eq hbase hverts hab hy
  rw [hE]
  constructor
  · intro hdisj hyJ
    exact Finset.disjoint_left.mp hdisj (by simp)
      (mem_triEdges_mk_iff.mpr ⟨haJ, hyJ, hya.symm⟩)
  · intro hyJ
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1
    rcases he1 with rfl | rfl | rfl
    · exact hbJ (mem_triEdges_mk_iff.mp he2).2.1
    · exact hyJ (mem_triEdges_mk_iff.mp he2).2.1
    · exact hbJ (mem_triEdges_mk_iff.mp he2).1

/-- Collision classification (lines 661-665): if two distinct sources `q₁, q₂ ∈ lt.Q`
meet a triangle `J` in `lt.H` on gates `s(a₁, z₁), s(a₂, z₂)` (with `b₁, b₂ ∉ J`),
and replacement free pages `T(q₁, y₁)` and `T(q₂, y₂)` with `y₁, y₂ ∉ J` share an edge,
then either:
1. (Common tail) `a₁ = a₂ ∧ y₁ = y₂`, or
2. (Common head) `z₁ = z₂ ∧ y₁ = b₂ ∧ y₂ = b₁ ∧ isBlue lt.O s(a₁, a₂)`. -/
theorem freePage_collision_classification {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q₁ q₂ J : Finset V} {a₁ b₁ z₁ a₂ b₂ z₂ y₁ y₂ : V}
    (hq1 : q₁ ∈ lt.Q) (hq2 : q₂ ∈ lt.Q) (hne : q₁ ≠ q₂)
    (hJ : lt.H.IsNClique 3 J)
    (hab1 : a₁ ≠ b₁) (haz1 : a₁ ≠ z₁) (hbz1 : b₁ ≠ z₁)
    (hab2 : a₂ ≠ b₂) (haz2 : a₂ ≠ z₂) (hbz2 : b₂ ≠ z₂)
    (hq1_eq : q₁ = {a₁, b₁, z₁}) (hq2_eq : q₂ = {a₂, b₂, z₂})
    (hbase1 : sourceBaseSet lt.O q₁ = {s(a₁, b₁)})
    (hbase2 : sourceBaseSet lt.O q₂ = {s(a₂, b₂)})
    (hverts1 : sourceBaseVerts lt.O q₁ = {a₁, b₁})
    (hverts2 : sourceBaseVerts lt.O q₂ = {a₂, b₂})
    (hg1 : s(a₁, z₁) ∈ triEdges J) (hg2 : s(a₂, z₂) ∈ triEdges J)
    (hb1J : b₁ ∉ J) (hb2J : b₂ ∉ J)
    (hy1 : y₁ ∈ freeApices lt q₁) (hy2 : y₂ ∈ freeApices lt q₂)
    (hy1J : y₁ ∉ J) (hy2J : y₂ ∉ J)
    (hcoll : ¬ Disjoint (triEdges (freePageOf lt.O q₁ y₁)) (triEdges (freePageOf lt.O q₂ y₂))) :
    (a₁ = a₂ ∧ y₁ = y₂) ∨
    (z₁ = z₂ ∧ y₁ = b₂ ∧ y₂ = b₁ ∧ isBlue lt.O s(a₁, a₂)) := by
  have ha1J : a₁ ∈ J := (mem_triEdges_mk_iff.mp hg1).1
  have ha2J : a₂ ∈ J := (mem_triEdges_mk_iff.mp hg2).1
  have hb12 : b₁ ≠ b₂ :=
    source_other_base_ne_of_distinct_gates hq1 hq2 hne hJ.card_eq
      hab1 haz1 hbz1 hab2 haz2 hbz2 hq1_eq hq2_eq hg1 hg2
  obtain ⟨hy1a, hy1b, _, hF1, hE1, hH1, hax1, hbx1⟩ :=
    freePage_destruct hq1_eq hbase1 hverts1 hab1 hy1
  obtain ⟨hy2a, hy2b, _, hF2, hE2, hH2, hax2, hbx2⟩ :=
    freePage_destruct hq2_eq hbase2 hverts2 hab2 hy2
  rw [Finset.not_disjoint_iff] at hcoll
  obtain ⟨e, he1, he2⟩ := hcoll
  rw [hE1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he1
  rw [hE2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he2
  -- Bases cannot collide with anything in the other page.
  have hbase1_in_K : s(a₁, b₁) ∈ packEdges lt.K :=
    mem_packEdges_iff.mpr ⟨q₁, lt.Q_subset_K hq1,
      sourceBaseSet_subset_triEdges lt.O q₁ (by rw [hbase1]; simp)⟩
  have hbase2_in_K : s(a₂, b₂) ∈ packEdges lt.K :=
    mem_packEdges_iff.mpr ⟨q₂, lt.Q_subset_K hq2,
      sourceBaseSet_subset_triEdges lt.O q₂ (by rw [hbase2]; simp)⟩
  have hbase_ne : s(a₁, b₁) ≠ s(a₂, b₂) := by
    intro hEq
    have hm1 : s(a₁, b₁) ∈ triEdges q₁ :=
      sourceBaseSet_subset_triEdges lt.O q₁ (by rw [hbase1]; simp)
    have hm2 : s(a₁, b₁) ∈ triEdges q₂ := by
      rw [hEq]
      exact sourceBaseSet_subset_triEdges lt.O q₂ (by rw [hbase2]; simp)
    exact hne (owner_eq_of_mem_triEdges lt.Q_pack_G hq1 hq2 hm1 hm2)
  rcases he1 with rfl | rfl | rfl
  · rcases he2 with h | h | h
    · exact (hbase_ne h).elim
    · exact ((Finset.mem_sdiff.mp hax2).2 (h ▸ hbase1_in_K)).elim
    · exact ((Finset.mem_sdiff.mp hbx2).2 (h ▸ hbase1_in_K)).elim
  · rcases he2 with h | h | h
    · exact ((Finset.mem_sdiff.mp hax1).2 (h.symm ▸ hbase2_in_K)).elim
    · -- Common tail: s(a₁, y₁) = s(a₂, y₂)
      left
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨h1, h2⟩
      · exact (hy2J (h1 ▸ ha1J)).elim
    · -- Impossible: s(a₁, y₁) = s(b₂, y₂) since a₁ ∈ J while b₂, y₂ ∉ J
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hb2J (h1 ▸ ha1J)).elim
      · exact (hy2J (h1 ▸ ha1J)).elim
  · rcases he2 with h | h | h
    · exact ((Finset.mem_sdiff.mp hbx1).2 (h.symm ▸ hbase2_in_K)).elim
    · -- Impossible: s(b₁, y₁) = s(a₂, y₂) since a₂ ∈ J while b₁, y₁ ∉ J
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hb1J (h1.symm ▸ ha2J)).elim
      · exact (hy1J (h2.symm ▸ ha2J)).elim
    · -- Common head: s(b₁, y₁) = s(b₂, y₂)
      right
      rw [Sym2.eq_iff] at h
      have hy_swap : y₁ = b₂ ∧ y₂ = b₁ := by
        rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact (hb12 h1).elim
        · exact ⟨h2, h1.symm⟩
      rcases hy_swap with ⟨hy1_eq, hy2_eq⟩
      -- Show a₁ ∉ {a₂, z₂} and a₂ ∉ {a₁, z₁}
      have ha1_not2 : a₁ ≠ a₂ ∧ a₁ ≠ z₂ := by
        constructor
        · intro heq
          apply (Finset.mem_sdiff.mp hax1).2
          rw [heq, hy1_eq]
          exact hbase2_in_K
        · intro heq
          apply (Finset.mem_sdiff.mp hax1).2
          rw [heq, hy1_eq]
          exact mem_packEdges_iff.mpr ⟨q₂, lt.Q_subset_K hq2, by
            rw [hq2_eq, mem_triEdges_mk_iff]; exact ⟨by simp, by simp, hbz2.symm⟩⟩
      have ha2_not1 : a₂ ≠ z₁ := by
        intro heq
        apply (Finset.mem_sdiff.mp hax2).2
        rw [heq, hy2_eq]
        exact mem_packEdges_iff.mpr ⟨q₁, lt.Q_subset_K hq1, by
          rw [hq1_eq, mem_triEdges_mk_iff]; exact ⟨by simp, by simp, hbz1.symm⟩⟩
      -- Two edges s(a₁, z₁) and s(a₂, z₂) of triangle J must share a vertex, forcing z₁ = z₂
      have hsub1 : ({a₁, z₁} : Finset V) ⊆ J := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ha1J
        · exact (mem_triEdges_mk_iff.mp hg1).2.1
      have hsub2 : ({a₂, z₂} : Finset V) ⊆ J := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ha2J
        · exact (mem_triEdges_mk_iff.mp hg2).2.1
      have hcard_inter : 1 ≤ (({a₁, z₁} : Finset V) ∩ {a₂, z₂}).card := by
        have hunion : (({a₁, z₁} : Finset V) ∪ {a₂, z₂}).card ≤ 3 :=
          hJ.card_eq ▸ Finset.card_le_card (Finset.union_subset hsub1 hsub2)
        have hadd := Finset.card_union_add_card_inter ({a₁, z₁} : Finset V) {a₂, z₂}
        rw [Finset.card_pair haz1, Finset.card_pair haz2] at hadd
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (by omega : 0 < (({a₁, z₁} : Finset V) ∩ {a₂, z₂}).card)
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_insert, Finset.mem_singleton] at hw
      have hz_eq : z₁ = z₂ := by
        rcases hw.1 with rfl | rfl <;> rcases hw.2 with h2 | h2
        · exact (ha1_not2.1 h2).elim
        · exact (ha1_not2.2 h2).elim
        · exact (ha2_not1 h2.symm).elim
        · exact h2
      -- Prove s(a₁, a₂) is blue using triangle {a₁, a₂, b₁} in H
      have hblue_a12 : isBlue lt.O s(a₁, a₂) := by
        by_contra hred_a12
        have he_a1a2 : s(a₁, a₂) ∈ lt.H.edgeSet :=
          triEdges_subset_edgeSet_of_isNClique hJ
            (mem_triEdges_mk_iff.mpr ⟨ha1J, ha2J, ha1_not2.1⟩)
        have he_a1b1 : s(a₁, b₁) ∈ lt.H.edgeSet :=
          triEdges_subset_edgeSet_of_isNClique (lt.Q_pack_H.1 q₁ hq1)
            (sourceBaseSet_subset_triEdges lt.O q₁ (by rw [hbase1]; simp))
        have he_a2b1 : s(a₂, b₁) ∈ lt.H.edgeSet := by
          rw [← hy2_eq]
          exact triEdges_subset_edgeSet_of_isNClique hH2
            (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hy2a.symm⟩)
        have hT_H : lt.H.IsNClique 3 ({a₁, a₂, b₁} : Finset V) :=
          tri_of_edges_mem he_a1a2 he_a1b1 he_a2b1
        have hred_le := lt.H_redCount_le_one hT_H
        have hred_ab1 : isRed lt.O s(a₁, b₁) := by
          have hmem : s(a₁, b₁) ∈ sourceBaseSet lt.O q₁ := by rw [hbase1]; simp
          exact (Finset.mem_sdiff.mp hmem).2
        have hne_edges : s(a₁, a₂) ≠ s(a₁, b₁) := by
          intro hEq; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hb1J (h2 ▸ ha2J)
          · exact hb1J (h1 ▸ ha1J)
        have hsub_red : ({s(a₁, a₂), s(a₁, b₁)} : Finset (Sym2 V)) ⊆
            triEdges ({a₁, a₂, b₁} : Finset V) \ packEdges lt.O := by
          intro e' he'
          simp only [Finset.mem_insert, Finset.mem_singleton] at he'
          rcases he' with rfl | rfl
          · exact Finset.mem_sdiff.mpr
              ⟨mem_triEdges_mk_iff.mpr ⟨by simp, by simp, ha1_not2.1⟩, hred_a12⟩
          · exact Finset.mem_sdiff.mpr
              ⟨mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hab1⟩, hred_ab1⟩
        have hcard2 := Finset.card_le_card hsub_red
        rw [Finset.card_pair hne_edges] at hcard2
        unfold redCount at hred_le
        omega
      exact ⟨hz_eq, hy1_eq, hy2_eq, hblue_a12⟩

end ReplacementAndCollisions


section ContactClassification

variable {V : Type*} [DecidableEq V]

/-- All selected red bases of sources in `lt.Q`. -/
def allSelectedBases {G : SimpleGraph V} (lt : LexTriple G) : Finset (Sym2 V) :=
  lt.Q.biUnion (sourceBaseSet lt.O)

/-- All blue gates of sources in `lt.Q` having no free pages. -/
def zeroFreeGates {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  (zeroFreeSources lt).biUnion (sourceGates lt.O)

/-- A check triangle: a 1-red triangle in `H` avoiding all selected bases of `Q`
and all gates of sources with no free pages. -/
def IsCheckTri {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (J : Finset V) : Prop :=
  lt.H.IsNClique 3 J ∧
  redCount lt.O J = 1 ∧
  Disjoint (triEdges J) (allSelectedBases lt) ∧
  Disjoint (triEdges J) (zeroFreeGates lt)

instance instDecidablePredIsCheckTri {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : DecidablePred (IsCheckTri lt) := fun J => by
  unfold IsCheckTri
  infer_instance

/-- The sources in `lt.Q` sharing an edge with `J`. -/
def checkSources {G : SimpleGraph V} (lt : LexTriple G) (J : Finset V) : Finset (Finset V) :=
  lt.Q.filter (fun q => ¬ Disjoint (triEdges J) (triEdges q))

/-- A source `q ∈ lt.Q` is private if it has a one-gate check triangle. -/
def IsPrivateSource {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (q : Finset V) : Prop :=
  q ∈ lt.Q ∧ ∃ J, IsCheckTri lt J ∧ checkSources lt J = {q}

theorem isPrivateSource_iff_mem_triFinset {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} :
    IsPrivateSource lt q ↔
      q ∈ lt.Q ∧ ∃ J ∈ triFinset G, IsCheckTri lt J ∧ checkSources lt J = {q} := by
  unfold IsPrivateSource
  constructor
  · rintro ⟨hq, J, hJ, hcs⟩
    exact ⟨hq, J, mem_triFinset_iff.mpr (isNClique_deleteEdges_iff.mp hJ.1).1, hJ, hcs⟩
  · rintro ⟨hq, J, _, hJ, hcs⟩
    exact ⟨hq, J, hJ, hcs⟩

instance instDecidablePredIsPrivateSource {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : DecidablePred (IsPrivateSource lt) := fun _ =>
  decidable_of_iff _ isPrivateSource_iff_mem_triFinset.symm

theorem checkSources_subset_Q {G : SimpleGraph V} (lt : LexTriple G) (J : Finset V) :
    checkSources lt J ⊆ lt.Q :=
  Finset.filter_subset _ _

theorem IsCheckTri.red_edge_unoccupied {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J : Finset V} (hJ : IsCheckTri lt J) {e : Sym2 V}
    (he : e ∈ sourceBaseSet lt.O J) : e ∉ packEdges lt.K := by
  intro heK
  rw [packEdges_union, Finset.mem_union] at heK
  have heJ : e ∈ triEdges J := sourceBaseSet_subset_triEdges lt.O J he
  have heRed : isRed lt.O e := (Finset.mem_sdiff.mp he).2
  rcases heK with heA | heP
  · exact Finset.disjoint_left.mp (isNClique_deleteEdges_iff.mp hJ.1).2 heJ heA
  · obtain ⟨T, hTP, heT⟩ := mem_packEdges_iff.mp heP
    by_cases hTQ : T ∈ lt.Q
    · have heBase : e ∈ allSelectedBases lt :=
        Finset.mem_biUnion.mpr ⟨T, hTQ, Finset.mem_sdiff.mpr ⟨heT, heRed⟩⟩
      exact Finset.disjoint_left.mp hJ.2.2.1 heJ heBase
    · have hblue3 := lt.P_diff_Q_all_blue (Finset.mem_sdiff.mpr ⟨hTP, hTQ⟩)
      have hsum := blueCount_add_redCount (O := lt.O) (lt.P_pack_G.1 T hTP).card_eq
      have hred0 : redCount lt.O T = 0 := by omega
      exact heRed (redCount_eq_zero_iff.mp hred0 heT)

theorem IsCheckTri.inter_source_subset_gates {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q : Finset V} (hJ : IsCheckTri lt J) (hq : q ∈ lt.Q) :
    triEdges J ∩ triEdges q ⊆ sourceGates lt.O q := by
  intro e he
  rw [Finset.mem_inter] at he
  rw [← sourceBaseSet_union_sourceGates lt.O q, Finset.mem_union] at he
  rcases he.2 with hbase | hgate
  · exfalso
    exact Finset.disjoint_left.mp hJ.2.2.1 he.1
      (Finset.mem_biUnion.mpr ⟨q, hq, hbase⟩)
  · exact hgate

theorem IsCheckTri.ne_source {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q : Finset V} (hJ : IsCheckTri lt J) (hq : q ∈ lt.Q) :
    J ≠ q := by
  intro hEq
  subst hEq
  have hqred : redCount lt.O J = 1 := hJ.2.1
  have he : sourceBase lt.O J hqred ∈ sourceBaseSet lt.O J := by
    rw [sourceBaseSet_eq_singleton hqred]; exact Finset.mem_singleton_self _
  exact Finset.disjoint_left.mp hJ.2.2.1
    (sourceBaseSet_subset_triEdges lt.O J he)
    (Finset.mem_biUnion.mpr ⟨J, hq, he⟩)

theorem IsCheckTri.card_inter_source_le_one {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q : Finset V} (hJ : IsCheckTri lt J) (hq : q ∈ lt.Q) :
    (triEdges J ∩ triEdges q).card ≤ 1 :=
  card_inter_triEdges_le_one_of_ne hJ.1.card_eq (lt.Q_pack_G.1 q hq).card_eq (hJ.ne_source hq)

theorem disjoint_Q_sdiff_checkSources {G : SimpleGraph V}
    (lt : LexTriple G) (J : Finset V) :
    Disjoint (triEdges J) (packEdges (lt.Q \ checkSources lt J)) := by
  rw [Finset.disjoint_left]
  intro e heJ heRest
  obtain ⟨q, hqR, heq⟩ := mem_packEdges_iff.mp heRest
  rw [Finset.mem_sdiff, checkSources, Finset.mem_filter] at hqR
  exact hqR.2 ⟨hqR.1, fun hd => Finset.disjoint_left.mp hd heJ heq⟩

theorem IsCheckTri.freeApices_nonempty_of_mem_checkSources {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {lt : LexTriple G} {J q : Finset V} (hJ : IsCheckTri lt J)
    (hq : q ∈ checkSources lt J) : (freeApices lt q).Nonempty := by
  rw [checkSources, Finset.mem_filter] at hq
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hq0 : q ∈ zeroFreeSources lt := Finset.mem_filter.mpr ⟨hq.1, hemp⟩
  rw [Finset.not_disjoint_iff] at hq
  obtain ⟨e, heJ, heq⟩ := hq.2
  have heGate : e ∈ sourceGates lt.O q :=
    hJ.inter_source_subset_gates hq.1 (Finset.mem_inter.mpr ⟨heJ, heq⟩)
  exact Finset.disjoint_left.mp hJ.2.2.2 heJ
    (Finset.mem_biUnion.mpr ⟨q, hq0, heGate⟩)


end ContactClassification


section GreedyGrouping

variable {V : Type*} [DecidableEq V]


end GreedyGrouping


section PageCovers

variable {V : Type*} [DecidableEq V]


end PageCovers

end TuzaEndToEnd

end TuzaBelowEightThirds


