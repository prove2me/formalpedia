-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.untouched_boundary_source_and_free_page
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:39.884505+00:00
-- url     : https://prove2.me/submissions/6a859804-ba17-4e57-9662-cba65fdf66c3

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
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Theorems.hex_15.hex_46.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapO_pack
import Theorems.hex_4e.hex_16.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapO_card
import Theorems.hex_dc.hex_1f.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapA_card
import Theorems.hex_a1.hex_ef.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapA_one_blue
import Theorems.hex_67.hex_a8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swap_preserves_H_tri
import Theorems.hex_7c.hex_e8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_meets_source_iff_blue
import Theorems.hex_8f.hex_20.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_after_swap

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


theorem IsFreePageA.redCount_eq_one {G : SimpleGraph V} {O A P : Finset (Finset V)}
    {q F : Finset V} (hF : IsFreePageA G O A P q F) : redCount O F = 1 := by
  obtain ⟨e, _, heRed, heF, hother⟩ := hF.2
  have hEq : triEdges F \ packEdges O = {e} := by
    ext e'
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨he'F, he'Red⟩
      by_contra hne
      exact he'Red (hother e' he'F hne).1
    · rintro rfl
      exact ⟨heF, heRed⟩
  unfold redCount
  rw [hEq, Finset.card_singleton]


end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) {T : Finset V}
    (hT : IsBoundaryTri G lt.O lt.A lt.P T)
    (hR_unt : posOfBoundary lt.O lt.A T ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)) :
    boundarySource lt.O lt.P T ∈ Q lt.O lt.P ∧
    ¬ Disjoint (triEdges T) (triEdges (boundarySource lt.O lt.P T)) ∧
    hasFreePage G lt.O lt.A lt.P (boundarySource lt.O lt.P T) ∧
    (∀ q' ∈ Q lt.O lt.P, ¬ Disjoint (triEdges T) (triEdges q') →
      q' = boundarySource lt.O lt.P T) ∧
    (∀ F : Finset V, IsFreePageA G lt.O lt.A lt.P (boundarySource lt.O lt.P T) F →
      ¬ Disjoint (triEdges F) (triEdges (posOfBoundary lt.O lt.A T))) := by
  classical
  let R := posOfBoundary lt.O lt.A T
  have hRp : R ∈ pairedRoots lt.O lt.A := untouchedPairedRoots_subset _ _ _ hR_unt
  have hR_avoidQ : ∀ q ∈ Q lt.O lt.P, Disjoint (triEdges q) (triEdges R) :=
    (mem_untouchedPairedRoots_iff.mp hR_unt).2
  let S : Finset (Finset V) := {R}
  have hS : S ⊆ pairedRoots lt.O lt.A := Finset.singleton_subset_iff.mpr hRp
  let O' := swapO lt.O lt.A S
  let A' := swapA lt.O lt.A S
  have hO'_pack : IsTrianglePacking G O' :=
    swapO_pack lt.valid.O_pack lt.valid.A_pack lt.valid.A_one_blue hS
  have hO'_card : O'.card = lt.O.card :=
    swapO_card lt.valid.O_pack lt.valid.A_one_blue hS
  have hA'_pack : IsTrianglePacking G A' :=
    swapA_pack lt.valid.O_pack (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue hS
  have hA'_card : A'.card = lt.A.card :=
    swapA_card lt.valid.O_pack lt.valid.A_one_blue hS
  have hA'_blue : ∀ X ∈ A', blueCount O' X = 1 :=
    swapA_one_blue lt.valid.O_pack (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue hS
  have hQ_pres : ∀ q ∈ Q lt.O lt.P,
      (G.deleteEdges (packEdges A' : Set (Sym2 V))).IsNClique 3 q ∧ redCount O' q = 1 := by
    intro q hq
    have hqH := lt.valid.P_pack.1 q (Q_subset _ _ hq)
    have hdisjS : Disjoint (triEdges q) (packEdges S) := by
      rw [packEdges_singleton]; exact hR_avoidQ q hq
    have hp := swap_preserves_H_tri lt.valid.O_pack hS hqH hdisjS
    exact ⟨hp.1, hp.2.2.trans (mem_Q_iff.mp hq).2⟩
  have hQ_pack_H' : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V))) (Q lt.O lt.P) :=
    ⟨fun q hq => (hQ_pres q hq).1, (lt.valid.P_pack.subset (Q_subset _ _)).2⟩
  have ⟨hTH', hTred'⟩ := boundary_after_swap lt hS hT (Finset.mem_singleton_self R)
  obtain ⟨g, e, rho, hET, _, _, _, hg, _, hno0, hrho, heO, _, _, _, _, _⟩ := hT.edges_props
  -- Step 1: T must meet some source q ∈ Q lt.O lt.P!
  have hex_q : ∃ q ∈ Q lt.O lt.P, ¬ Disjoint (triEdges T) (triEdges q) := by
    by_contra hno
    push Not at hno
    have hT_disj_Q : Disjoint (triEdges T) (packEdges (Q lt.O lt.P)) := by
      rw [Finset.disjoint_left]
      intro x hxT hxQ
      obtain ⟨q, hqQ, hxq⟩ := mem_packEdges_iff.mp hxQ
      exact Finset.disjoint_left.mp (hno q hqQ) hxT hxq
    have hQ'pack : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V)))
        (insert T (Q lt.O lt.P)) := hQ_pack_H'.insert hTH' hT_disj_Q
    have hQ'_all_red : Q O' (insert T (Q lt.O lt.P)) = insert T (Q lt.O lt.P) := by
      ext x
      simp only [mem_Q_iff, Finset.mem_insert, and_iff_left_iff_imp]
      rintro (rfl | hxQ)
      · exact hTred'
      · exact (hQ_pres x (mem_Q_iff.mpr hxQ)).2
    have hT_notQ : T ∉ Q lt.O lt.P := notMem_of_disjoint_packEdges hT.1.card_eq hT_disj_Q
    have hle := lt.max_Q O' A' (insert T (Q lt.O lt.P))
      ⟨hO'_pack, hA'_pack, hA'_blue, hQ'pack⟩ hO'_card hA'_card
    rw [hQ'_all_red, Finset.card_insert_of_notMem hT_notQ] at hle
    omega
  have hq_spec : boundarySource lt.O lt.P T ∈ Q lt.O lt.P ∧
      ¬ Disjoint (triEdges T) (triEdges (boundarySource lt.O lt.P T)) := by
    simpa only [boundarySource, hex_q, ↓reduceDIte] using Classical.choose_spec hex_q
  let q := boundarySource lt.O lt.P T
  have he_in_q : e ∈ triEdges q :=
    (boundary_meets_source_iff_blue lt hET hg hrho hq_spec.1).mp hq_spec.2
  -- Step 2: q is unique!
  have hq_uniq : ∀ q' ∈ Q lt.O lt.P, ¬ Disjoint (triEdges T) (triEdges q') → q' = q := by
    intro q' hq' hm'
    have he_in_q' := (boundary_meets_source_iff_blue lt hET hg hrho hq').mp hm'
    exact owner_eq_of_mem_triEdges (isTrianglePacking_deleteEdges_iff.mp
      (lt.valid.P_pack.subset (Q_subset _ _))).1 hq' hq_spec.1 he_in_q' he_in_q
  -- Step 3: q has a free page!
  have hq_free : hasFreePage G lt.O lt.A lt.P q := by
    by_contra hnoF
    exact hno0 q hq_spec.1 hnoF he_in_q
  -- Step 4: Every free page F of q must meet R!
  have hF_meets_R : ∀ F : Finset V, IsFreePageA G lt.O lt.A lt.P q F →
      ¬ Disjoint (triEdges F) (triEdges R) := by
    intro F hF hFR
    have hF_disjS : Disjoint (triEdges F) (packEdges S) := by
      rw [packEdges_singleton]; exact hFR
    have hF_pres := swap_preserves_H_tri lt.valid.O_pack hS hF.1 hF_disjS
    have hF_red' : redCount O' F = 1 := hF_pres.2.2.trans hF.redCount_eq_one
    obtain ⟨eb, heb_q, heb_red, heb_F, hF_other⟩ := hF.2
    let Q_er := (Q lt.O lt.P).erase q
    have hQ_er_pack : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V))) Q_er :=
      hQ_pack_H'.subset (Finset.erase_subset q _)
    -- T is disjoint from packEdges Q_er.
    have hT_disj_Qer : Disjoint (triEdges T) (packEdges Q_er) := by
      rw [Finset.disjoint_left]
      intro x hxT hxQe
      obtain ⟨q', hq'e, hxq'⟩ := mem_packEdges_iff.mp hxQe
      rw [Finset.mem_erase] at hq'e
      exact hq'e.1 (hq_uniq q' hq'e.2 (fun hd => Finset.disjoint_left.mp hd hxT hxq'))
    -- F is disjoint from packEdges Q_er.
    have hF_disj_Qer : Disjoint (triEdges F) (packEdges Q_er) := by
      rw [Finset.disjoint_left]
      intro x hxF hxQe
      obtain ⟨q', hq'e, hxq'⟩ := mem_packEdges_iff.mp hxQe
      rw [Finset.mem_erase] at hq'e
      by_cases hxeq : x = eb
      · subst hxeq
        exact hq'e.1 (owner_eq_of_mem_triEdges lt.P_pack_G
          (Q_subset _ _ hq'e.2) (Q_subset _ _ hq_spec.1) hxq' heb_q)
      · exact (hF_other x hxF hxeq).2
          (mem_packEdges_iff.mpr ⟨q', Finset.mem_union_right _ (Q_subset _ _ hq'e.2), hxq'⟩)
    -- F is disjoint from T!
    have hF_disj_T : Disjoint (triEdges F) (triEdges T) := by
      rw [hET, Finset.disjoint_left]
      intro x hxF hxT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with hxEq | hxEq | hxEq <;> subst x
      · exact Finset.disjoint_left.mp (isNClique_deleteEdges_iff.mp hF.1).2 hxF
          (Finset.mem_sdiff.mp hg).1
      · by_cases he_eb : e = eb
        · exact heb_red (he_eb ▸ heO)
        · exact (hF_other e hxF he_eb).2
            (mem_packEdges_iff.mpr ⟨q, Finset.mem_union_right _ (Q_subset _ _ hq_spec.1), he_in_q⟩)
      · by_cases hrho_eb : rho = eb
        · exact hrho (hrho_eb ▸ triEdges_source_subset_E_init (G := G) (O := lt.O) (A := lt.A)
            hq_spec.1 heb_q)
        · exact hrho (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (hF_other rho hxF hrho_eb).1)))
    have hQ1 : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V))) (insert T Q_er) :=
      hQ_er_pack.insert hTH' hT_disj_Qer
    have hF_disj_Q1 : Disjoint (triEdges F) (packEdges (insert T Q_er)) := by
      rw [packEdges_insert, Finset.disjoint_union_right]
      exact ⟨hF_disj_T, hF_disj_Qer⟩
    have hQ2 : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V)))
        (insert F (insert T Q_er)) := hQ1.insert hF_pres.1 hF_disj_Q1
    have hQ2_all_red : Q O' (insert F (insert T Q_er)) = insert F (insert T Q_er) := by
      ext x
      simp only [mem_Q_iff, Finset.mem_insert, and_iff_left_iff_imp]
      rintro (rfl | rfl | hxQe)
      · exact hF_red'
      · exact hTred'
      · exact (hQ_pres x (Finset.mem_of_mem_erase hxQe)).2
    have hnT : T ∉ Q_er := notMem_of_disjoint_packEdges hT.1.card_eq hT_disj_Qer
    have hnF : F ∉ insert T Q_er := notMem_of_disjoint_packEdges hF.1.card_eq hF_disj_Q1
    have hQpos : 1 ≤ (Q lt.O lt.P).card := Finset.card_pos.mpr ⟨q, hq_spec.1⟩
    have hle := lt.max_Q O' A' (insert F (insert T Q_er))
      ⟨hO'_pack, hA'_pack, hA'_blue, hQ2⟩ hO'_card hA'_card
    rw [hQ2_all_red, Finset.card_insert_of_notMem hnF, Finset.card_insert_of_notMem hnT,
      Finset.card_erase_of_mem hq_spec.1] at hle
    omega
  exact ⟨hq_spec.1, hq_spec.2, hq_free, hq_uniq, hF_meets_R⟩
