-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.markCount_le_three
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:52.354157+00:00
-- url     : https://prove2.me/submissions/5c75c432-bb21-4cb5-be42-8e9103cf95bd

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
import Theorems.hex_a8.hex_73.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tet_destruct_around_face

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TetrahedronGeometry

variable {V : Type*} [DecidableEq V]


/-- Every face of a `K_4` tetrahedron contains one of its two opposite designated edges. -/
theorem face_contains_desig {u F : Finset V} {e₁ e₂ : Sym2 V}
    (hu : u.card = 4) (hF : F.card = 3) (hFu : F ⊆ u)
    (he₁ : e₁ ∈ tetEdges u) (he₂ : e₂ ∈ tetEdges u)
    (hvd : EdgesVertexDisjoint e₁ e₂) :
    e₁ ∈ triEdges F ∨ e₂ ∈ triEdges F := by
  obtain ⟨a, b, z, x, hab, _, _, _, _, _, _, hFeq, hdes⟩ :=
    tet_destruct_around_face hu hF hFu he₁ he₂ hvd
  have habF : s(a, b) ∈ triEdges F := by
    rw [hFeq]
    exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hab⟩
  rcases hdes with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact Or.inl habF
  · exact Or.inr habF


end TetrahedronGeometry


section MarkedPackingDef


end MarkedPackingDef


section OwnershipAndIntersection

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end OwnershipAndIntersection


section GeneralExchange

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end GeneralExchange


section Step1

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end Step1


section Step2

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end Step2


section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]


end MainTheorems

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

theorem solution (mp : MarkedPacking G₀) {T : Finset V} (hTN : T ∈ mp.N) :
    markCount mp T ≤ 3 := by
  have hTcard : T.card = 3 := (mp.N_packing.1 T hTN).card_eq
  have hspine_ex : ∀ σ ∈ triMarksOf mp T, ∃ e ∈ triEdges T, e ∈ triEdges σ := by
    intro σ hσ
    rw [triMarksOf, Finset.mem_filter] at hσ
    obtain ⟨e, heσ, heT⟩ := Finset.not_disjoint_iff.mp hσ.2
    exact ⟨e, heT, heσ⟩
  have htet_le := card_tetMarksOf_le_one mp hTN
  by_cases hU0 : (tetMarksOf mp T).card = 0
  · obtain ⟨e₀, _⟩ := triEdges_nonempty_of_card_three hTcard
    have hM_le : (triMarksOf mp T).card ≤ (triEdges T).card := by
      refine Finset.card_le_card_of_injOn
        (fun σ => if h : σ ∈ triMarksOf mp T then Classical.choose (hspine_ex σ h) else e₀)
        ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_coe] at hσ ⊢
        simp only [hσ, ↓reduceDIte]
        exact (Classical.choose_spec (hspine_ex σ hσ)).1
      · intro σ₁ hσ₁ σ₂ hσ₂ hEq
        simp only [Finset.mem_coe] at hσ₁ hσ₂
        dsimp only at hEq
        simp only [hσ₁, hσ₂, ↓reduceDIte] at hEq
        have hs1 := (Classical.choose_spec (hspine_ex σ₁ hσ₁)).2
        have hs2 := (Classical.choose_spec (hspine_ex σ₂ hσ₂)).2
        rw [hEq] at hs1
        exact owner_eq_of_mem_triEdges mp.M_packing
          (Finset.mem_filter.mp hσ₁).1 (Finset.mem_filter.mp hσ₂).1 hs1 hs2
    rw [card_triEdges_of_card_three hTcard] at hM_le
    rw [markCount, hU0]
    omega
  · have hU1 : (tetMarksOf mp T).card = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hU1
    have hu_mem : u ∈ tetMarksOf mp T := hu_eq ▸ Finset.mem_singleton_self u
    have huU : u ∈ mp.U := (Finset.mem_filter.mp hu_mem).1
    have hTsub : T ⊆ u.verts := (tet_owner_unique mp huU hTN (Finset.mem_filter.mp hu_mem).2).2
    have hdes := face_contains_desig (mp.U_clique u huU).card_eq hTcard hTsub
      (mp.U_desig1_mem u huU) (mp.U_desig2_mem u huU) (mp.U_desig_vdisj u huU)
    have hex_d : ∃ d ∈ triEdges T, d ∉ packEdges mp.M := by
      rcases hdes with h1 | h2
      · exact ⟨u.desig1, h1, mp.U_desig1_notMem_M u huU⟩
      · exact ⟨u.desig2, h2, mp.U_desig2_notMem_M u huU⟩
    obtain ⟨d, hdT, hdM⟩ := hex_d
    have hM_le : (triMarksOf mp T).card ≤ ((triEdges T).erase d).card := by
      refine Finset.card_le_card_of_injOn
        (fun σ => if h : σ ∈ triMarksOf mp T then Classical.choose (hspine_ex σ h) else d)
        ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_coe] at hσ ⊢
        simp only [hσ, ↓reduceDIte]
        have hspec := Classical.choose_spec (hspine_ex σ hσ)
        refine Finset.mem_erase.mpr ⟨?_, hspec.1⟩
        intro hEq
        apply hdM
        exact mem_packEdges_iff.mpr ⟨σ, (Finset.mem_filter.mp hσ).1, hEq ▸ hspec.2⟩
      · intro σ₁ hσ₁ σ₂ hσ₂ hEq
        simp only [Finset.mem_coe] at hσ₁ hσ₂
        dsimp only at hEq
        simp only [hσ₁, hσ₂, ↓reduceDIte] at hEq
        have hs1 := (Classical.choose_spec (hspine_ex σ₁ hσ₁)).2
        have hs2 := (Classical.choose_spec (hspine_ex σ₂ hσ₂)).2
        rw [hEq] at hs1
        exact owner_eq_of_mem_triEdges mp.M_packing
          (Finset.mem_filter.mp hσ₁).1 (Finset.mem_filter.mp hσ₂).1 hs1 hs2
    rw [Finset.card_erase_of_mem hdT, card_triEdges_of_card_three hTcard] at hM_le
    rw [markCount, hU1]
    omega
