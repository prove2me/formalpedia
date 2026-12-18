-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.step2_candidate_cover_or_exchange
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:52.650711+00:00
-- url     : https://prove2.me/submissions/9f4a9e96-ddb4-4177-b2da-682f8ffa6a27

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
import Theorems.hex_7d.hex_b3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_exchange_marked_packing
import Theorems.hex_a8.hex_73.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tet_destruct_around_face
import Theorems.hex_c3.hex_55.Thm_TuzaBelowEightThirds_TuzaEndToEnd_step2_mixed_type_disjoint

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


theorem tri_owner_unique (mp : MarkedPacking G₀) {σ T : Finset V}
    (hσ : σ ∈ mp.M) (hTN : T ∈ mp.N) (hmeet : ¬ Disjoint (triEdges σ) (triEdges T)) :
    triEdges σ ∩ packEdges mp.N = triEdges σ ∩ triEdges T ∧
      (triEdges σ ∩ triEdges T).card = 1 := by
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨e, heσ, heT⟩ := hmeet
  have heInter : e ∈ triEdges σ ∩ packEdges mp.N :=
    Finset.mem_inter.mpr ⟨heσ, mem_packEdges_iff.mpr ⟨T, hTN, heT⟩⟩
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (mp.M_inter_card σ hσ)
  have he_eq : e = e₀ := Finset.mem_singleton.mp (he₀ ▸ heInter)
  subst he_eq
  have hEq : triEdges σ ∩ packEdges mp.N = triEdges σ ∩ triEdges T := by
    ext f
    constructor
    · intro hf
      rw [he₀, Finset.mem_singleton] at hf
      subst hf
      exact Finset.mem_inter.mpr ⟨heσ, heT⟩
    · intro hf
      rw [Finset.mem_inter] at hf
      exact Finset.mem_inter.mpr ⟨hf.1, mem_packEdges_iff.mpr ⟨T, hTN, hf.2⟩⟩
  exact ⟨hEq, hEq ▸ mp.M_inter_card σ hσ⟩


/-- Destructuring a packing triangle `T ∈ mp.N` and a triangle mark `σ ∈ triMarksOf mp T`
around their unique shared spine `s(a, b)`. -/
theorem exists_triMark_destruct (mp : MarkedPacking G₀) {T σ : Finset V}
    (hTN : T ∈ mp.N) (hσ : σ ∈ triMarksOf mp T) :
    ∃ a b z x : V,
      a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ x ∧ b ≠ x ∧ z ≠ x ∧
      T = {a, b, z} ∧ σ = {a, b, x} ∧
      triEdges σ ∩ packEdges mp.N = {s(a, b)} ∧
      triEdges T ∩ triEdges σ = {s(a, b)} := by
  rw [triMarksOf, Finset.mem_filter] at hσ
  obtain ⟨hσM, hmeet⟩ := hσ
  obtain ⟨e, heσ, heT⟩ := Finset.not_disjoint_iff.mp hmeet
  obtain ⟨a, _, b, _, hab, rfl⟩ := mem_triEdges_iff.mp heT
  obtain ⟨z, _, haz, hbz, hTeq, hTEeq⟩ :=
    tri_destruct_of_mem_triEdges (mp.N_packing.1 T hTN).card_eq heT
  obtain ⟨x, _, hax, hbx, hσeq, hσEeq⟩ :=
    tri_destruct_of_mem_triEdges (mp.M_packing.1 σ hσM).card_eq heσ
  have hzx : z ≠ x := by
    intro hEq
    have hσT : σ = T := by rw [hσeq, hTeq, hEq]
    have hcard := mp.M_inter_card σ hσM
    have hsub : triEdges T ⊆ packEdges mp.N := fun f hf => mem_packEdges_iff.mpr ⟨T, hTN, hf⟩
    rw [hσT, Finset.inter_eq_left.mpr hsub,
      card_triEdges_of_card_three (mp.N_packing.1 T hTN).card_eq] at hcard
    omega
  have habInter : s(a, b) ∈ triEdges σ ∩ packEdges mp.N :=
    Finset.mem_inter.mpr ⟨heσ, mem_packEdges_iff.mpr ⟨T, hTN, heT⟩⟩
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (mp.M_inter_card σ hσM)
  have he₀eq : s(a, b) = e₀ := Finset.mem_singleton.mp (he₀ ▸ habInter)
  have hInterN : triEdges σ ∩ packEdges mp.N = {s(a, b)} := by rw [he₀, he₀eq]
  have hInterT : triEdges T ∩ triEdges σ = {s(a, b)} := by
    ext f
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hfT, hfσ⟩
      have hfN : f ∈ triEdges σ ∩ packEdges mp.N :=
        Finset.mem_inter.mpr ⟨hfσ, mem_packEdges_iff.mpr ⟨T, hTN, hfT⟩⟩
      rwa [hInterN, Finset.mem_singleton] at hfN
    · rintro rfl
      exact ⟨heT, heσ⟩
  exact ⟨a, b, z, x, hab, haz, hbz, hax, hbx, hzx, hTeq, hσeq, hInterN, hInterT⟩


end OwnershipAndIntersection


section GeneralExchange

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end GeneralExchange


section Step1

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


 theorem disjoint_triMark_packEdges_sdiff_owner (mp : MarkedPacking G₀)
    {T σ : Finset V} (hTN : T ∈ mp.N) (hσ : σ ∈ triMarksOf mp T) :
    Disjoint (triEdges σ) (packEdges (mp.N \ {T})) := by
  rw [mp.N_packing.packEdges_sdiff (Finset.singleton_subset_iff.mpr hTN), packEdges_singleton]
  rw [triMarksOf, Finset.mem_filter] at hσ
  have hEq := (tri_owner_unique mp hσ.1 hTN hσ.2).1
  rw [Finset.disjoint_left]
  intro e heσ heDiff
  rw [Finset.mem_sdiff] at heDiff
  have heInter : e ∈ triEdges σ ∩ packEdges mp.N := Finset.mem_inter.mpr ⟨heσ, heDiff.1⟩
  rw [hEq, Finset.mem_inter] at heInter
  exact heDiff.2 heInter.2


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

theorem solution (mp : MarkedPacking G₀)
    (hle1 : ∀ T ∈ mp.N, markCount mp T ≤ 1) :
    (∃ E : Finset (Sym2 V), IsTriangleCover G₀ E ∧
      E.card + mp.M.card + mp.U.card ≤ 3 * mp.N.card) ∨
    (∃ mp' : MarkedPacking G₀, mp'.N.card = mp.N.card + 1 ∧
      mp.M.card + mp.U.card ≤ mp'.M.card + mp'.U.card + 9) := by
  let N_M : Finset (Finset V) := mp.N.filter (fun T => (triMarksOf mp T).card = 1)
  let N_U : Finset (Finset V) := mp.N.filter (fun T => (tetMarksOf mp T).card = 1)
  let N_0 : Finset (Finset V) := mp.N.filter (fun T => markCount mp T = 0)
  have hNM_disj_NU : Disjoint N_M N_U := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    have hTN : T ∈ mp.N := (Finset.mem_filter.mp h1).1
    have hc1 : (triMarksOf mp T).card = 1 := (Finset.mem_filter.mp h1).2
    have hc2 : (tetMarksOf mp T).card = 1 := (Finset.mem_filter.mp h2).2
    have hle := hle1 T hTN
    unfold markCount at hle
    omega
  have hNMU_disj_N0 : Disjoint (N_M ∪ N_U) N_0 := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    have hc0 : markCount mp T = 0 := (Finset.mem_filter.mp h2).2
    rw [Finset.mem_union] at h1
    rcases h1 with hM | hU
    · have hcM : (triMarksOf mp T).card = 1 := (Finset.mem_filter.mp hM).2
      unfold markCount at hc0; omega
    · have hcU : (tetMarksOf mp T).card = 1 := (Finset.mem_filter.mp hU).2
      unfold markCount at hc0; omega
  have hN_part : (N_M ∪ N_U) ∪ N_0 = mp.N := by
    ext T
    simp only [N_M, N_U, N_0, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hTN, _⟩ | ⟨hTN, _⟩) | ⟨hTN, _⟩) <;> exact hTN
    · intro hTN
      have hle := hle1 T hTN
      unfold markCount at hle ⊢
      by_cases hM : (triMarksOf mp T).card = 1
      · exact Or.inl (Or.inl ⟨hTN, hM⟩)
      · by_cases hU : (tetMarksOf mp T).card = 1
        · exact Or.inl (Or.inr ⟨hTN, hU⟩)
        · exact Or.inr ⟨hTN, by omega⟩
  have hN_card_sum : N_M.card + N_U.card + N_0.card = mp.N.card := by
    rw [← Finset.card_union_of_disjoint hNM_disj_NU,
      ← Finset.card_union_of_disjoint hNMU_disj_N0, hN_part]
  -- Bijections `N_M.card = mp.M.card` and `N_U.card = mp.U.card`
  have hNM_card_eq : N_M.card = mp.M.card := by
    refine (Finset.card_bij
      (fun σ hσ => Classical.choose (exists_unique_tri_owner mp hσ)) ?_ ?_ ?_).symm
    · intro σ hσ
      have hspec := Classical.choose_spec (exists_unique_tri_owner mp hσ)
      have hTN : Classical.choose (exists_unique_tri_owner mp hσ) ∈ mp.N := hspec.1.1
      have hpos : 0 < (triMarksOf mp (Classical.choose (exists_unique_tri_owner mp hσ))).card :=
        Finset.card_pos.mpr ⟨σ, hspec.1.2⟩
      have hle := hle1 _ hTN
      unfold markCount at hle
      exact Finset.mem_filter.mpr ⟨hTN, by omega⟩
    · intro σ₁ hσ₁ σ₂ hσ₂ hEq
      have hs1 := (Classical.choose_spec (exists_unique_tri_owner mp hσ₁)).1
      have hs2 := (Classical.choose_spec (exists_unique_tri_owner mp hσ₂)).1
      rw [hEq] at hs1
      have hle := hle1 _ hs2.1
      have hcard1 : (triMarksOf mp (Classical.choose (exists_unique_tri_owner mp hσ₂))).card ≤ 1 := by
        unfold markCount at hle; omega
      exact Finset.card_le_one.mp hcard1 σ₁ hs1.2 σ₂ hs2.2
    · intro T hT
      have hTN : T ∈ mp.N := (Finset.mem_filter.mp hT).1
      have hcard1 : (triMarksOf mp T).card = 1 := (Finset.mem_filter.mp hT).2
      obtain ⟨σ, hσ_eq⟩ := Finset.card_eq_one.mp hcard1
      have hσ_mem : σ ∈ triMarksOf mp T := hσ_eq ▸ Finset.mem_singleton_self σ
      have hσM : σ ∈ mp.M := (Finset.mem_filter.mp hσ_mem).1
      refine ⟨σ, hσM, ?_⟩
      exact ((Classical.choose_spec (exists_unique_tri_owner mp hσM)).2 T ⟨hTN, hσ_mem⟩).symm
  have hNU_card_eq : N_U.card = mp.U.card := by
    refine (Finset.card_bij
      (fun u hu => Classical.choose (exists_unique_tet_owner mp hu)) ?_ ?_ ?_).symm
    · intro u hu
      have hspec := Classical.choose_spec (exists_unique_tet_owner mp hu)
      have hTN : Classical.choose (exists_unique_tet_owner mp hu) ∈ mp.N := hspec.1.1
      have hpos : 0 < (tetMarksOf mp (Classical.choose (exists_unique_tet_owner mp hu))).card :=
        Finset.card_pos.mpr ⟨u, hspec.1.2⟩
      have hle := hle1 _ hTN
      unfold markCount at hle
      exact Finset.mem_filter.mpr ⟨hTN, by omega⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      have hs1 := (Classical.choose_spec (exists_unique_tet_owner mp hu₁)).1
      have hs2 := (Classical.choose_spec (exists_unique_tet_owner mp hu₂)).1
      rw [hEq] at hs1
      have hle := hle1 _ hs2.1
      have hcard1 : (tetMarksOf mp (Classical.choose (exists_unique_tet_owner mp hu₂))).card ≤ 1 := by
        unfold markCount at hle; omega
      exact Finset.card_le_one.mp hcard1 u₁ hs1.2 u₂ hs2.2
    · intro T hT
      have hTN : T ∈ mp.N := (Finset.mem_filter.mp hT).1
      have hcard1 : (tetMarksOf mp T).card = 1 := (Finset.mem_filter.mp hT).2
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
      have hu_mem : u ∈ tetMarksOf mp T := hu_eq ▸ Finset.mem_singleton_self u
      have huU : u ∈ mp.U := (Finset.mem_filter.mp hu_mem).1
      refine ⟨u, huU, ?_⟩
      exact ((Classical.choose_spec (exists_unique_tet_owner mp huU)).2 T ⟨hTN, hu_mem⟩).symm
  -- Build the candidate cover `E₀ = E_unmarked ∪ E_tri ∪ E_tet`
  let E_unmarked : Finset (Sym2 V) := packEdges N_0
  let E_tri : Finset (Sym2 V) :=
    N_M.biUnion (fun T => (triMarksOf mp T).biUnion (fun σ =>
      (triEdges T ∩ triEdges σ) ∪ triEdges ((T \ σ) ∪ (σ \ T))))
  let E_tet : Finset (Sym2 V) :=
    mp.U.biUnion (fun u => {u.desig1, u.desig2})
  let E₀ : Finset (Sym2 V) := E_unmarked ∪ E_tri ∪ E_tet
  have hE_unmarked_card : E_unmarked.card = 3 * N_0.card :=
    card_packEdges_of_packing (mp.N_packing.subset (Finset.filter_subset _ _))
  have hE_tri_card : E_tri.card ≤ 2 * N_M.card := by
    calc
      E_tri.card ≤ ∑ T ∈ N_M,
          ((triMarksOf mp T).biUnion (fun σ =>
            (triEdges T ∩ triEdges σ) ∪ triEdges ((T \ σ) ∪ (σ \ T)))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ N_M, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro T hT
        have hTN : T ∈ mp.N := (Finset.mem_filter.mp hT).1
        have hcard1 : (triMarksOf mp T).card = 1 := (Finset.mem_filter.mp hT).2
        obtain ⟨σ, hσ_eq⟩ := Finset.card_eq_one.mp hcard1
        have hσ_mem : σ ∈ triMarksOf mp T := hσ_eq ▸ Finset.mem_singleton_self σ
        obtain ⟨a, b, z, x, hab, haz, hbz, hax, hbx, hzx, hTeq, hσeq, _, hInterT⟩ :=
          exists_triMark_destruct mp hTN hσ_mem
        have hsymm : (T \ σ) ∪ (σ \ T) = {z, x} := by
          rw [hTeq, hσeq]
          ext v
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨rfl | rfl | rfl, hnot⟩ | ⟨rfl | rfl | rfl, hnot⟩)
            · exact (hnot (Or.inl rfl)).elim
            · exact (hnot (Or.inr (Or.inl rfl))).elim
            · exact Or.inl rfl
            · exact (hnot (Or.inl rfl)).elim
            · exact (hnot (Or.inr (Or.inl rfl))).elim
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · left; exact ⟨Or.inr (Or.inr rfl), by simp [haz.symm, hbz.symm, hzx]⟩
            · right; exact ⟨Or.inr (Or.inr rfl), by simp [hax.symm, hbx.symm, hzx.symm]⟩
        have htri_zx : triEdges ({z, x} : Finset V) = {s(z, x)} := by
          ext e
          refine Sym2.ind (fun p q => ?_) e
          simp only [mem_triEdges_mk_iff, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨rfl | rfl, rfl | rfl, hpq⟩
            · exact (hpq rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (hpq rfl).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨Or.inl rfl, Or.inr rfl, hzx⟩
            · exact ⟨Or.inr rfl, Or.inl rfl, hzx.symm⟩
        rw [hσ_eq, Finset.singleton_biUnion, hInterT, hsymm, htri_zx]
        exact (Finset.card_union_le _ _).trans (by simp)
      _ = 2 * N_M.card := by simp [Nat.mul_comm]
  have hE_tet_card : E_tet.card ≤ 2 * mp.U.card := by
    calc
      E_tet.card ≤ ∑ u ∈ mp.U, ({u.desig1, u.desig2} : Finset (Sym2 V)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ mp.U, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro u _
        exact (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * mp.U.card := by simp [Nat.mul_comm]
  have hE₀_card : E₀.card + mp.M.card + mp.U.card ≤ 3 * mp.N.card := by
    have hu1 : E₀.card ≤ E_unmarked.card + E_tri.card + E_tet.card :=
      (Finset.card_union_le (E_unmarked ∪ E_tri) E_tet).trans
        (Nat.add_le_add_right (Finset.card_union_le E_unmarked E_tri) _)
    omega
  -- Check if `E₀` is already a triangle cover of `G₀`
  by_cases hcov : IsTriangleCover G₀ E₀
  · exact Or.inl ⟨E₀, hcov, hE₀_card⟩
  · -- Otherwise, obtain an uncovered triangle `J` avoiding `E₀`
    right
    unfold IsTriangleCover at hcov
    push Not at hcov
    obtain ⟨J, hJtri, hJdisj⟩ := hcov
    -- `E₀` hits every triangle in `mp.N`, hence `J ∉ mp.N`
    have hE₀_hits_N : ∀ T ∈ mp.N, ¬ Disjoint (triEdges T) E₀ := by
      intro T hTN
      have hTpart : T ∈ (N_M ∪ N_U) ∪ N_0 := hN_part.symm ▸ hTN
      rw [Finset.mem_union, Finset.mem_union] at hTpart
      rcases hTpart with (hTM | hTU) | hT0
      · have hcard1 : (triMarksOf mp T).card = 1 := (Finset.mem_filter.mp hTM).2
        obtain ⟨σ, hσ_eq⟩ := Finset.card_eq_one.mp hcard1
        have hσ_mem : σ ∈ triMarksOf mp T := hσ_eq ▸ Finset.mem_singleton_self σ
        obtain ⟨e, heσ, heT⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hσ_mem).2
        refine Finset.not_disjoint_iff.mpr ⟨e, heT, ?_⟩
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨T, hTM, Finset.mem_biUnion.mpr ⟨σ, hσ_mem, ?_⟩⟩
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨heT, heσ⟩)
      · have hcard1 : (tetMarksOf mp T).card = 1 := (Finset.mem_filter.mp hTU).2
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
        have hu_mem : u ∈ tetMarksOf mp T := hu_eq ▸ Finset.mem_singleton_self u
        have huU : u ∈ mp.U := (Finset.mem_filter.mp hu_mem).1
        have hTsub : T ⊆ u.verts := (tet_owner_unique mp huU hTN (Finset.mem_filter.mp hu_mem).2).2
        have hdes := face_contains_desig (mp.U_clique u huU).card_eq
          (mp.N_packing.1 T hTN).card_eq hTsub
          (mp.U_desig1_mem u huU) (mp.U_desig2_mem u huU) (mp.U_desig_vdisj u huU)
        rcases hdes with h1 | h2
        · refine Finset.not_disjoint_iff.mpr ⟨u.desig1, h1, ?_⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huU, by simp⟩)
        · refine Finset.not_disjoint_iff.mpr ⟨u.desig2, h2, ?_⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huU, by simp⟩)
      · obtain ⟨e, heT⟩ := triEdges_nonempty_of_card_three (mp.N_packing.1 T hTN).card_eq
        refine Finset.not_disjoint_iff.mpr ⟨e, heT, ?_⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_packEdges_iff.mpr ⟨T, hT0, heT⟩))
    have hJnotN : J ∉ mp.N := fun hJN => hE₀_hits_N J hJN hJdisj
    -- Let `X` be the subset of `mp.N` sharing an edge with `J`
    let X : Finset (Finset V) := mp.N.filter (fun T => ¬ Disjoint (triEdges J) (triEdges T))
    have hXN : X ⊆ mp.N := Finset.filter_subset _ _
    -- Every `T ∈ X` is marked (cannot belong to `N_0`)
    have hX_marked : ∀ T ∈ X, T ∈ N_M ∨ T ∈ N_U := by
      intro T hTX
      have hTN : T ∈ mp.N := hXN hTX
      have hmeet : ¬ Disjoint (triEdges J) (triEdges T) := (Finset.mem_filter.mp hTX).2
      have hTpart : T ∈ (N_M ∪ N_U) ∪ N_0 := hN_part.symm ▸ hTN
      rw [Finset.mem_union, Finset.mem_union] at hTpart
      rcases hTpart with hMU | hT0
      · exact hMU
      · exfalso
        obtain ⟨e, heJ, heT⟩ := Finset.not_disjoint_iff.mp hmeet
        have heE₀ : e ∈ E₀ :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (mem_packEdges_iff.mpr ⟨T, hT0, heT⟩))
        exact Finset.disjoint_left.mp hJdisj heJ heE₀
    -- Count occupied edges and free edges of `J`: `X.card ≤ 3` and `(triEdges J \ packEdges mp.N).card = 3 - X.card`
    have hJ_inter_X : triEdges J ∩ packEdges mp.N = X.biUnion (fun T => triEdges J ∩ triEdges T) := by
      ext e
      simp only [Finset.mem_inter, mem_packEdges_iff, Finset.mem_biUnion, X, Finset.mem_filter]
      constructor
      · rintro ⟨heJ, T, hTN, heT⟩
        exact ⟨T, ⟨hTN, Finset.not_disjoint_iff.mpr ⟨e, heJ, heT⟩⟩, heJ, heT⟩
      · rintro ⟨T, ⟨hTN, _⟩, heJ, heT⟩
        exact ⟨heJ, T, hTN, heT⟩
    have hJ_inter_card : (triEdges J ∩ packEdges mp.N).card = X.card := by
      rw [hJ_inter_X, Finset.card_biUnion]
      · calc
          ∑ T ∈ X, (triEdges J ∩ triEdges T).card = ∑ _T ∈ X, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro T hTX
            have hTN : T ∈ mp.N := hXN hTX
            have hneJT : J ≠ T := fun hEq => hJnotN (hEq ▸ hTN)
            have hle1' := card_inter_triEdges_le_one_of_ne hJtri.card_eq
              (mp.N_packing.1 T hTN).card_eq hneJT
            obtain ⟨e, heJ, heT⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hTX).2
            have hpos : 0 < (triEdges J ∩ triEdges T).card :=
              Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨heJ, heT⟩⟩
            omega
          _ = X.card := by simp
      · intro T₁ h1 T₂ h2 hne
        exact (mp.N_packing.2 (hXN h1) (hXN h2) hne).mono
          Finset.inter_subset_right Finset.inter_subset_right
    have hX_card_le3 : X.card ≤ 3 := by
      calc
        X.card = (triEdges J ∩ packEdges mp.N).card := hJ_inter_card.symm
        _ ≤ (triEdges J).card := Finset.card_le_card Finset.inter_subset_left
        _ = 3 := card_triEdges_of_card_three hJtri.card_eq
    have hJ_free_card : (triEdges J \ packEdges mp.N).card = 3 - X.card := by
      have hsum := Finset.card_union_of_disjoint
        (Finset.disjoint_sdiff_inter (triEdges J) (packEdges mp.N))
      rw [Finset.sdiff_union_inter, card_triEdges_of_card_three hJtri.card_eq, hJ_inter_card] at hsum
      omega
    -- Step (1) mark loss equals `X.card`
    have howned_X_card : (triMarksOwnedBy mp X).card + (tetMarksOwnedBy mp X).card = X.card := by
      have hMX_eq : (triMarksOwnedBy mp X).card = (X ∩ N_M).card := by
        refine Finset.card_bij
          (fun σ hσ => Classical.choose (exists_unique_tri_owner mp (Finset.mem_filter.mp hσ).1))
          ?_ ?_ ?_
        · intro σ hσ
          have hσM : σ ∈ mp.M := (Finset.mem_filter.mp hσ).1
          obtain ⟨e, heσ, heX⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hσ).2
          obtain ⟨T, hTX, heT⟩ := mem_packEdges_iff.mp heX
          have hTN : T ∈ mp.N := hXN hTX
          have hσT : σ ∈ triMarksOf mp T :=
            Finset.mem_filter.mpr ⟨hσM, Finset.not_disjoint_iff.mpr ⟨e, heσ, heT⟩⟩
          have hspec := Classical.choose_spec (exists_unique_tri_owner mp hσM)
          have hEq : Classical.choose (exists_unique_tri_owner mp hσM) = T :=
            (hspec.2 T ⟨hTN, hσT⟩).symm
          rw [hEq]
          have hpos : 0 < (triMarksOf mp T).card := Finset.card_pos.mpr ⟨σ, hσT⟩
          have hle := hle1 T hTN
          unfold markCount at hle
          exact Finset.mem_inter.mpr ⟨hTX, Finset.mem_filter.mpr ⟨hTN, by omega⟩⟩
        · intro σ₁ hσ₁ σ₂ hσ₂ hEq
          have h1 := (Classical.choose_spec (exists_unique_tri_owner mp (Finset.mem_filter.mp hσ₁).1)).1
          have h2 := (Classical.choose_spec (exists_unique_tri_owner mp (Finset.mem_filter.mp hσ₂).1)).1
          rw [hEq] at h1
          have hle := hle1 _ h2.1
          have hcard1 :
              (triMarksOf mp (Classical.choose (exists_unique_tri_owner mp (Finset.mem_filter.mp hσ₂).1))).card ≤ 1 := by
            unfold markCount at hle; omega
          exact Finset.card_le_one.mp hcard1 σ₁ h1.2 σ₂ h2.2
        · intro T hT
          rw [Finset.mem_inter] at hT
          have hTX : T ∈ X := hT.1
          have hTN : T ∈ mp.N := (Finset.mem_filter.mp hT.2).1
          have hcard1 : (triMarksOf mp T).card = 1 := (Finset.mem_filter.mp hT.2).2
          obtain ⟨σ, hσ_eq⟩ := Finset.card_eq_one.mp hcard1
          have hσT : σ ∈ triMarksOf mp T := hσ_eq ▸ Finset.mem_singleton_self σ
          have hσM : σ ∈ mp.M := (Finset.mem_filter.mp hσT).1
          obtain ⟨e, heσ, heT⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hσT).2
          have hσX : σ ∈ triMarksOwnedBy mp X :=
            Finset.mem_filter.mpr ⟨hσM, Finset.not_disjoint_iff.mpr
              ⟨e, heσ, mem_packEdges_iff.mpr ⟨T, hTX, heT⟩⟩⟩
          refine ⟨σ, hσX, ?_⟩
          exact ((Classical.choose_spec (exists_unique_tri_owner mp hσM)).2 T ⟨hTN, hσT⟩).symm
      have hUX_eq : (tetMarksOwnedBy mp X).card = (X ∩ N_U).card := by
        refine Finset.card_bij
          (fun u hu => Classical.choose (exists_unique_tet_owner mp (Finset.mem_filter.mp hu).1))
          ?_ ?_ ?_
        · intro u hu
          have huU : u ∈ mp.U := (Finset.mem_filter.mp hu).1
          obtain ⟨e, heu, heX⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hu).2
          obtain ⟨T, hTX, heT⟩ := mem_packEdges_iff.mp heX
          have hTN : T ∈ mp.N := hXN hTX
          have huT : u ∈ tetMarksOf mp T :=
            Finset.mem_filter.mpr ⟨huU, Finset.not_disjoint_iff.mpr ⟨e, heu, heT⟩⟩
          have hspec := Classical.choose_spec (exists_unique_tet_owner mp huU)
          have hEq : Classical.choose (exists_unique_tet_owner mp huU) = T :=
            (hspec.2 T ⟨hTN, huT⟩).symm
          rw [hEq]
          have hpos : 0 < (tetMarksOf mp T).card := Finset.card_pos.mpr ⟨u, huT⟩
          have hle := hle1 T hTN
          unfold markCount at hle
          exact Finset.mem_inter.mpr ⟨hTX, Finset.mem_filter.mpr ⟨hTN, by omega⟩⟩
        · intro u₁ hu₁ u₂ hu₂ hEq
          have h1 := (Classical.choose_spec (exists_unique_tet_owner mp (Finset.mem_filter.mp hu₁).1)).1
          have h2 := (Classical.choose_spec (exists_unique_tet_owner mp (Finset.mem_filter.mp hu₂).1)).1
          rw [hEq] at h1
          have hle := hle1 _ h2.1
          have hcard1 :
              (tetMarksOf mp (Classical.choose (exists_unique_tet_owner mp (Finset.mem_filter.mp hu₂).1))).card ≤ 1 := by
            unfold markCount at hle; omega
          exact Finset.card_le_one.mp hcard1 u₁ h1.2 u₂ h2.2
        · intro T hT
          rw [Finset.mem_inter] at hT
          have hTX : T ∈ X := hT.1
          have hTN : T ∈ mp.N := (Finset.mem_filter.mp hT.2).1
          have hcard1 : (tetMarksOf mp T).card = 1 := (Finset.mem_filter.mp hT.2).2
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
          have huT : u ∈ tetMarksOf mp T := hu_eq ▸ Finset.mem_singleton_self u
          have huU : u ∈ mp.U := (Finset.mem_filter.mp huT).1
          obtain ⟨e, heu, heT⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp huT).2
          have huX : u ∈ tetMarksOwnedBy mp X :=
            Finset.mem_filter.mpr ⟨huU, Finset.not_disjoint_iff.mpr
              ⟨e, heu, mem_packEdges_iff.mpr ⟨T, hTX, heT⟩⟩⟩
          refine ⟨u, huX, ?_⟩
          exact ((Classical.choose_spec (exists_unique_tet_owner mp huU)).2 T ⟨hTN, huT⟩).symm
      rw [hMX_eq, hUX_eq, ← Finset.card_union_of_disjoint
        (hNM_disj_NU.mono Finset.inter_subset_right Finset.inter_subset_right)]
      congr 1
      ext T
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hTX, _⟩ | ⟨hTX, _⟩) <;> exact hTX
      · intro hTX
        rcases hX_marked T hTX with hM | hU
        · exact Or.inl ⟨hTX, hM⟩
        · exact Or.inr ⟨hTX, hU⟩
    -- Existence of a valid replacement `R` for each `T ∈ X`
    have hex_repl : ∀ T ∈ X, ∃ R : Finset V, IsStep2Repl mp J T R := by
      intro T hTX
      have hTN : T ∈ mp.N := hXN hTX
      rcases hX_marked T hTX with hTM | hTU
      · have hcard1 : (triMarksOf mp T).card = 1 := (Finset.mem_filter.mp hTM).2
        obtain ⟨σ, hσ_eq⟩ := Finset.card_eq_one.mp hcard1
        exact ⟨σ, Or.inl (hσ_eq ▸ Finset.mem_singleton_self σ)⟩
      · have hcard1 : (tetMarksOf mp T).card = 1 := (Finset.mem_filter.mp hTU).2
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
        have huT : u ∈ tetMarksOf mp T := hu_eq ▸ Finset.mem_singleton_self u
        have huU : u ∈ mp.U := (Finset.mem_filter.mp huT).1
        obtain ⟨_, hTsub⟩ := tet_owner_unique mp huU hTN (Finset.mem_filter.mp huT).2
        obtain ⟨a, b, z, x, hab, haz, hax, hbz, hbx, hzx, huverts, hTeq, hdes⟩ :=
          tet_destruct_around_face (mp.U_clique u huU).card_eq
            (mp.N_packing.1 T hTN).card_eq hTsub
            (mp.U_desig1_mem u huU) (mp.U_desig2_mem u huU) (mp.U_desig_vdisj u huU)
        have hab_notJ : s(a, b) ∉ triEdges J := by
          intro hmem
          have hE : s(a, b) ∈ E₀ := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huU, ?_⟩)
            rcases hdes with ⟨h1, _⟩ | ⟨_, h2⟩
            · simp [h1]
            · simp [h2]
          exact Finset.disjoint_left.mp hJdisj hmem hE
        obtain ⟨e, heJ, heT⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hTX).2
        rw [hTeq, triEdges_triple hab haz hbz, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_singleton] at heT
        rcases heT with rfl | rfl | rfl
        · exact (hab_notJ heJ).elim
        · exact ⟨{b, z, x}, Or.inr ⟨u, huT, a, b, z, x, hab, haz, hax, hbz, hbx, hzx,
            huverts, hTeq, hdes, heJ, rfl⟩⟩
        · -- Swap `a` and `b` so that `s(b, z) ∈ triEdges J` becomes the `a`-`z` edge
          refine ⟨{a, z, x}, Or.inr ⟨u, huT, b, a, z, x, hab.symm, hbz, hbx, haz, hax, hzx,
            ?_, ?_, ?_, heJ, rfl⟩⟩
          · rw [huverts]; ext v; simp; tauto
          · rw [hTeq]; ext v; simp; tauto
          · rcases hdes with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1.trans Sym2.eq_swap, h2⟩
            · exact Or.inr ⟨h1, h2.trans Sym2.eq_swap⟩
    -- Properties of any single Step 2 replacement `R` of `T ∈ X`
    have hrepl_props : ∀ T ∈ X, ∀ R : Finset V, IsStep2Repl mp J T R →
        G₀.IsNClique 3 R ∧
        Disjoint (triEdges R) (triEdges J) ∧
        Disjoint (triEdges R) (packEdges (mp.N \ X)) ∧
        (triEdges R \ packEdges mp.N).card ≤ 2 ∧
        (∀ e ∈ triEdges R \ packEdges mp.N,
          e ∈ packEdges (triMarksOwnedBy mp X) ∨ e ∈ tetPackEdges (tetMarksOwnedBy mp X)) := by
      intro T hTX R hR
      have hTN : T ∈ mp.N := hXN hTX
      rcases hR with hRtri | ⟨u, huT, a, b, z, x, hab, haz, hax, hbz, hbx, hzx,
          huverts, hTeq, hdes, hazJ, rfl⟩
      · have hRM : R ∈ mp.M := (Finset.mem_filter.mp hRtri).1
        obtain ⟨a, b, z, x, hab, haz, hbz, hax, hbx, hzx, hTeq, hReq, hInterN, hInterT⟩ :=
          exists_triMark_destruct mp hTN hRtri
        have hTM : T ∈ N_M := by
          have hpos : 0 < (triMarksOf mp T).card := Finset.card_pos.mpr ⟨R, hRtri⟩
          have hle := hle1 T hTN
          unfold markCount at hle
          exact Finset.mem_filter.mpr ⟨hTN, by omega⟩
        have habE₀ : s(a, b) ∈ E₀ := by
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨T, hTM, Finset.mem_biUnion.mpr ⟨R, hRtri, ?_⟩⟩))
          exact Finset.mem_union_left _ (hInterT ▸ Finset.mem_singleton_self _)
        have hzxE₀ : s(z, x) ∈ E₀ := by
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨T, hTM, Finset.mem_biUnion.mpr ⟨R, hRtri, ?_⟩⟩))
          refine Finset.mem_union_right _ (mem_triEdges_mk_iff.mpr ⟨?_, ?_, hzx⟩)
          · refine Finset.mem_union_left _ ?_
            rw [Finset.mem_sdiff, hTeq, hReq]
            exact ⟨by simp, by simp [haz.symm, hbz.symm, hzx]⟩
          · refine Finset.mem_union_right _ ?_
            rw [Finset.mem_sdiff, hTeq, hReq]
            exact ⟨by simp, by simp [hax.symm, hbx.symm, hzx.symm]⟩
        have hdisj_RJ : Disjoint (triEdges R) (triEdges J) := by
          have hab_notJ : s(a, b) ∉ triEdges J := fun h => Finset.disjoint_left.mp hJdisj h habE₀
          have hzx_notJ : s(z, x) ∉ triEdges J := fun h => Finset.disjoint_left.mp hJdisj h hzxE₀
          have hzJ : z ∈ J := by
            obtain ⟨e, heJ, heT⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hTX).2
            rw [hTeq, triEdges_triple hab haz hbz, Finset.mem_insert, Finset.mem_insert,
              Finset.mem_singleton] at heT
            rcases heT with rfl | rfl | rfl
            · exact (hab_notJ heJ).elim
            · exact mem_of_mem_edge_of_mem_triEdges heJ (by simp)
            · exact mem_of_mem_edge_of_mem_triEdges heJ (by simp)
          rw [Finset.disjoint_left]
          intro e heR heJ
          rw [hReq, triEdges_triple hab hax hbx, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at heR
          have hxJ : x ∈ J := by
            rcases heR with rfl | rfl | rfl
            · exact (hab_notJ heJ).elim
            · exact mem_of_mem_edge_of_mem_triEdges heJ (by simp)
            · exact mem_of_mem_edge_of_mem_triEdges heJ (by simp)
          exact hzx_notJ (mem_triEdges_mk_iff.mpr ⟨hzJ, hxJ, hzx⟩)
        have hdisj_rem : Disjoint (triEdges R) (packEdges (mp.N \ X)) := by
          refine (disjoint_triMark_packEdges_sdiff_owner mp hTN hRtri).mono_right ?_
          apply packEdges_mono
          intro S hS
          rw [Finset.mem_sdiff] at hS ⊢
          exact ⟨hS.1, fun hST => hS.2 ((Finset.mem_singleton.mp hST) ▸ hTX)⟩
        have hR_owned : R ∈ triMarksOwnedBy mp X := by
          obtain ⟨e, heR, heT⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hRtri).2
          exact Finset.mem_filter.mpr ⟨hRM, Finset.not_disjoint_iff.mpr
            ⟨e, heR, mem_packEdges_iff.mpr ⟨T, hTX, heT⟩⟩⟩
        exact ⟨mp.M_packing.1 R hRM, hdisj_RJ, hdisj_rem,
          (card_sdiff_packEdges_of_mem_M mp hRM).le,
          fun e he => Or.inl (mem_packEdges_iff.mpr ⟨R, hR_owned, (Finset.mem_sdiff.mp he).1⟩)⟩
      · have huU : u ∈ mp.U := (Finset.mem_filter.mp huT).1
        obtain ⟨huOwner, _⟩ := tet_owner_unique mp huU hTN (Finset.mem_filter.mp huT).2
        have hRT_card : ({b, z, x} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hzx]
          · simp [hbz, hbx]
        have hRT_sub : ({b, z, x} : Finset V) ⊆ u.verts := by
          rw [huverts]
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        have hRT_tri : G₀.IsNClique 3 ({b, z, x} : Finset V) :=
          isNClique_three_of_subset_four (mp.U_clique u huU) hRT_sub hRT_card
        have hab_notJ : s(a, b) ∉ triEdges J := by
          intro hmem
          have hE : s(a, b) ∈ E₀ := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huU, ?_⟩)
            rcases hdes with ⟨h1, _⟩ | ⟨_, h2⟩
            · simp [h1]
            · simp [h2]
          exact Finset.disjoint_left.mp hJdisj hmem hE
        have hzx_notJ : s(z, x) ∉ triEdges J := by
          intro hmem
          have hE : s(z, x) ∈ E₀ := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huU, ?_⟩)
            rcases hdes with ⟨_, h2⟩ | ⟨h1, _⟩
            · simp [h2]
            · simp [h1]
          exact Finset.disjoint_left.mp hJdisj hmem hE
        have hdisj_RJ : Disjoint (triEdges ({b, z, x} : Finset V)) (triEdges J) := by
          rw [triEdges_triple hbz hbx hzx, Finset.disjoint_left]
          intro e heR heJ
          simp only [Finset.mem_insert, Finset.mem_singleton] at heR
          have haJ : a ∈ J := mem_of_mem_edge_of_mem_triEdges hazJ (by simp)
          have hzJ : z ∈ J := mem_of_mem_edge_of_mem_triEdges hazJ (by simp)
          rcases heR with rfl | rfl | rfl
          · have hbJ : b ∈ J := mem_of_mem_edge_of_mem_triEdges heJ (by simp)
            exact hab_notJ (mem_triEdges_mk_iff.mpr ⟨haJ, hbJ, hab⟩)
          · have hxJ : x ∈ J := mem_of_mem_edge_of_mem_triEdges heJ (by simp)
            exact hzx_notJ (mem_triEdges_mk_iff.mpr ⟨hzJ, hxJ, hzx⟩)
          · exact hzx_notJ heJ
        have hdisj_rem : Disjoint (triEdges ({b, z, x} : Finset V)) (packEdges (mp.N \ X)) := by
          rw [mp.N_packing.packEdges_sdiff hXN, Finset.disjoint_left]
          intro e heR heDiff
          rw [Finset.mem_sdiff] at heDiff
          have heu : e ∈ tetEdges u.verts := triEdges_subset_tetEdges hRT_sub heR
          have heT : e ∈ triEdges T := huOwner ▸ Finset.mem_inter.mpr ⟨heu, heDiff.1⟩
          exact heDiff.2 (mem_packEdges_iff.mpr ⟨T, hTX, heT⟩)
        have hRT_sdiff_card : (triEdges ({b, z, x} : Finset V) \ packEdges mp.N).card ≤ 2 := by
          have hbz_mem_R : s(b, z) ∈ triEdges ({b, z, x} : Finset V) :=
            mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hbz⟩
          have hbz_mem_N : s(b, z) ∈ packEdges mp.N :=
            mem_packEdges_iff.mpr ⟨T, hTN, hTeq ▸ mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hbz⟩⟩
          have hsub : triEdges ({b, z, x} : Finset V) \ packEdges mp.N ⊆
              (triEdges ({b, z, x} : Finset V)).erase s(b, z) := by
            intro e he
            rw [Finset.mem_sdiff] at he
            exact Finset.mem_erase.mpr ⟨fun hEq => he.2 (hEq ▸ hbz_mem_N), he.1⟩
          calc
            (triEdges ({b, z, x} : Finset V) \ packEdges mp.N).card
                ≤ ((triEdges ({b, z, x} : Finset V)).erase s(b, z)).card :=
              Finset.card_le_card hsub
            _ = (triEdges ({b, z, x} : Finset V)).card - 1 := Finset.card_erase_of_mem hbz_mem_R
            _ = 2 := by rw [card_triEdges_of_card_three hRT_card]
        have hu_owned : u ∈ tetMarksOwnedBy mp X := by
          obtain ⟨e, heu, heT⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp huT).2
          exact Finset.mem_filter.mpr ⟨huU, Finset.not_disjoint_iff.mpr
            ⟨e, heu, mem_packEdges_iff.mpr ⟨T, hTX, heT⟩⟩⟩
        exact ⟨hRT_tri, hdisj_RJ, hdisj_rem, hRT_sdiff_card,
          fun e he => Or.inr (mem_tetPackEdges_iff.mpr
            ⟨u, hu_owned, triEdges_subset_tetEdges hRT_sub (Finset.mem_sdiff.mp he).1⟩)⟩
    -- Pairwise edge-disjointness of replacements for distinct `T₁, T₂ ∈ X`
    have hrepl_pw : ∀ T₁ ∈ X, ∀ T₂ ∈ X, T₁ ≠ T₂ →
        ∀ R₁ R₂ : Finset V, IsStep2Repl mp J T₁ R₁ → IsStep2Repl mp J T₂ R₂ →
          Disjoint (triEdges R₁) (triEdges R₂) := by
      intro T₁ h1 T₂ h2 hne R₁ R₂ hR₁ hR₂
      have hT₁N : T₁ ∈ mp.N := hXN h1
      have hT₂N : T₂ ∈ mp.N := hXN h2
      rcases hR₁ with h1M | ⟨u₁, hu₁T, a₁, b₁, z₁, x₁, hab₁, haz₁, hax₁, hbz₁, hbx₁, hzx₁,
          hu₁verts, hT₁eq, hdes₁, haz₁J, rfl⟩
      · rcases hR₂ with h2M | ⟨u₂, hu₂T, a₂, b₂, z₂, x₂, hab₂, haz₂, hax₂, hbz₂, hbx₂, hzx₂,
            hu₂verts, hT₂eq, hdes₂, haz₂J, rfl⟩
        · -- Both triangle marks
          have hneR : R₁ ≠ R₂ := fun hEq =>
            hne (tri_owner_eq_of_mem mp hT₁N hT₂N h1M (hEq ▸ h2M))
          exact mp.M_packing.2 (Finset.mem_filter.mp h1M).1 (Finset.mem_filter.mp h2M).1 hneR
        · -- Mixed: `T₁` triangle mark, `T₂` tetrahedral mark
          have hu₂U : u₂ ∈ mp.U := (Finset.mem_filter.mp hu₂T).1
          have hu₂Owner := (tet_owner_unique mp hu₂U hT₂N (Finset.mem_filter.mp hu₂T).2).1
          exact (step2_mixed_type_disjoint mp hJtri.card_eq hT₂N hT₁N hne.symm hu₂U h1M
            hab₂ haz₂ hax₂ hbz₂ hbx₂ hzx₂ hu₂verts hT₂eq hdes₂ hu₂Owner haz₂J
            (Finset.mem_filter.mp h1).2).symm
      · rcases hR₂ with h2M | ⟨u₂, hu₂T, a₂, b₂, z₂, x₂, hab₂, haz₂, hax₂, hbz₂, hbx₂, hzx₂,
            hu₂verts, hT₂eq, hdes₂, haz₂J, rfl⟩
        · -- Mixed: `T₁` tetrahedral mark, `T₂` triangle mark
          have hu₁U : u₁ ∈ mp.U := (Finset.mem_filter.mp hu₁T).1
          have hu₁Owner := (tet_owner_unique mp hu₁U hT₁N (Finset.mem_filter.mp hu₁T).2).1
          exact step2_mixed_type_disjoint mp hJtri.card_eq hT₁N hT₂N hne hu₁U h2M
            hab₁ haz₁ hax₁ hbz₁ hbx₁ hzx₁ hu₁verts hT₁eq hdes₁ hu₁Owner haz₁J
            (Finset.mem_filter.mp h2).2
        · -- Both tetrahedral marks
          have hu₁U : u₁ ∈ mp.U := (Finset.mem_filter.mp hu₁T).1
          have hu₂U : u₂ ∈ mp.U := (Finset.mem_filter.mp hu₂T).1
          have hne_u : u₁ ≠ u₂ := fun hEq =>
            hne (tet_owner_eq_of_mem mp hT₁N hT₂N hu₁T (hEq ▸ hu₂T))
          have hsub₁ : ({b₁, z₁, x₁} : Finset V) ⊆ u₁.verts := by
            rw [hu₁verts]; intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with rfl | rfl | rfl <;> simp
          have hsub₂ : ({b₂, z₂, x₂} : Finset V) ⊆ u₂.verts := by
            rw [hu₂verts]; intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with rfl | rfl | rfl <;> simp
          exact (mp.U_disj hu₁U hu₂U hne_u).mono
            (triEdges_subset_tetEdges hsub₁) (triEdges_subset_tetEdges hsub₂)
    -- Select one replacement `repl T` per `T ∈ X` and form `I = insert J (X.image repl)`
    let repl : Finset V → Finset V :=
      fun T => if h : T ∈ X then Classical.choose (hex_repl T h) else ∅
    have hrepl_spec : ∀ T (hT : T ∈ X), IsStep2Repl mp J T (repl T) := by
      intro T hT
      simp only [repl, hT, ↓reduceDIte]
      exact Classical.choose_spec (hex_repl T hT)
    let I_rep : Finset (Finset V) := X.image repl
    have hrepl_inj : Set.InjOn repl (X : Set (Finset V)) := by
      intro T₁ h1 T₂ h2 hEq
      by_contra hne
      have hdisj := hrepl_pw T₁ h1 T₂ h2 hne (repl T₁) (repl T₂)
        (hrepl_spec T₁ h1) (hrepl_spec T₂ h2)
      have htri1 := (hrepl_props T₁ h1 (repl T₁) (hrepl_spec T₁ h1)).1
      obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three htri1.card_eq
      exact Finset.disjoint_left.mp hdisj he (hEq ▸ he)
    have hI_rep_card : I_rep.card = X.card := Finset.card_image_of_injOn hrepl_inj
    have hI_rep_pack : IsTrianglePacking G₀ I_rep := by
      refine ⟨?_, ?_⟩
      · intro R hR
        obtain ⟨T, hTX, rfl⟩ := Finset.mem_image.mp hR
        exact (hrepl_props T hTX (repl T) (hrepl_spec T hTX)).1
      · intro R₁ h1 R₂ h2 hne
        obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
        obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
        have hneT : T₁ ≠ T₂ := fun hEq => hne (hEq ▸ rfl)
        exact hrepl_pw T₁ hT₁ T₂ hT₂ hneT (repl T₁) (repl T₂)
          (hrepl_spec T₁ hT₁) (hrepl_spec T₂ hT₂)
    have hJ_disj_Irep : Disjoint (triEdges J) (packEdges I_rep) := by
      rw [Finset.disjoint_right]
      intro e heI heJ
      obtain ⟨R, hRI, heR⟩ := mem_packEdges_iff.mp heI
      obtain ⟨T, hTX, rfl⟩ := Finset.mem_image.mp hRI
      exact Finset.disjoint_left.mp
        (hrepl_props T hTX (repl T) (hrepl_spec T hTX)).2.1 heR heJ
    have hJ_notMem_Irep : J ∉ I_rep :=
      notMem_of_disjoint_packEdges hJtri.card_eq hJ_disj_Irep
    let I : Finset (Finset V) := insert J I_rep
    have hI_pack : IsTrianglePacking G₀ I := hI_rep_pack.insert hJtri hJ_disj_Irep
    have hI_card : I.card = X.card + 1 := by
      rw [Finset.card_insert_of_notMem hJ_notMem_Irep, hI_rep_card]
    have hJ_disj_rem : Disjoint (triEdges J) (packEdges (mp.N \ X)) := by
      rw [Finset.disjoint_right]
      intro e heRem heJ
      obtain ⟨T, hTRem, heT⟩ := mem_packEdges_iff.mp heRem
      rw [Finset.mem_sdiff] at hTRem
      exact hTRem.2 (Finset.mem_filter.mpr ⟨hTRem.1, Finset.not_disjoint_iff.mpr ⟨e, heJ, heT⟩⟩)
    have hI_disj : Disjoint (packEdges I) (packEdges (mp.N \ X)) := by
      rw [packEdges_insert]
      refine Finset.disjoint_union_left.mpr ⟨hJ_disj_rem, ?_⟩
      rw [Finset.disjoint_left]
      intro e heI heRem
      obtain ⟨R, hRI, heR⟩ := mem_packEdges_iff.mp heI
      obtain ⟨T, hTX, rfl⟩ := Finset.mem_image.mp hRI
      exact Finset.disjoint_left.mp
        (hrepl_props T hTX (repl T) (hrepl_spec T hTX)).2.2.1 heR heRem
    -- Free edges: `F_owned` from `I_rep`, `F_other` from `J`
    let F_owned : Finset (Sym2 V) := packEdges I_rep \ packEdges mp.N
    let F_other : Finset (Sym2 V) := triEdges J \ packEdges mp.N
    have hF_cover : packEdges I \ packEdges mp.N ⊆ F_owned ∪ F_other := by
      intro e he
      rw [packEdges_insert, Finset.mem_sdiff, Finset.mem_union] at he
      rcases he.1 with heJ | heIrep
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨heJ, he.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heIrep, he.2⟩)
    have hF_owned_mem : ∀ e ∈ F_owned,
        e ∈ packEdges (triMarksOwnedBy mp X) ∨ e ∈ tetPackEdges (tetMarksOwnedBy mp X) := by
      intro e he
      rw [Finset.mem_sdiff] at he
      obtain ⟨R, hRI, heR⟩ := mem_packEdges_iff.mp he.1
      obtain ⟨T, hTX, rfl⟩ := Finset.mem_image.mp hRI
      exact (hrepl_props T hTX (repl T) (hrepl_spec T hTX)).2.2.2.2 e
        (Finset.mem_sdiff.mpr ⟨heR, he.2⟩)
    have hF_owned_card : F_owned.card ≤ 2 * X.card := by
      have hsub : F_owned ⊆ X.biUnion (fun T => triEdges (repl T) \ packEdges mp.N) := by
        intro e he
        rw [Finset.mem_sdiff] at he
        obtain ⟨R, hRI, heR⟩ := mem_packEdges_iff.mp he.1
        obtain ⟨T, hTX, rfl⟩ := Finset.mem_image.mp hRI
        exact Finset.mem_biUnion.mpr ⟨T, hTX, Finset.mem_sdiff.mpr ⟨heR, he.2⟩⟩
      calc
        F_owned.card ≤ (X.biUnion (fun T => triEdges (repl T) \ packEdges mp.N)).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ T ∈ X, (triEdges (repl T) \ packEdges mp.N).card := Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ X, (2 : ℕ) := by
          apply Finset.sum_le_sum
          intro T hTX
          exact (hrepl_props T hTX (repl T) (hrepl_spec T hTX)).2.2.2.1
        _ = 2 * X.card := by simp [Nat.mul_comm]
    have hF_other_card : F_other.card = 3 - X.card := hJ_free_card
    obtain ⟨mp', hN', hloss⟩ := exchange_marked_packing mp hXN hI_pack hI_card hI_disj
      hF_cover hF_owned_mem
    exact ⟨mp', hN', by omega⟩
