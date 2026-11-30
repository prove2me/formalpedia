-- Prove2me | solution 1 for GlobalTheory.HermNbr.card_nbrs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:39:53.0148+00:00
-- url     : https://prove2.me/submissions/6116ca46-8331-4747-9894-17291a28d17e

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_HermNbr_perp_congr
import Theorems.hex_c0.hex_ed.Thm_GlobalTheory_HermNbr_nb_congr
import Theorems.hex_39.hex_e5.Thm_GlobalTheory_HermNbr_isStep_unit_smul
import Theorems.hex_f7.hex_90.Thm_GlobalTheory_HermNbr_nb_unit_smul
import Theorems.hex_2c.hex_b6.Thm_GlobalTheory_HermNbr_sub_mem_of_mk_eq
import Theorems.hex_d6.hex_f2.Thm_GlobalTheory_HermNbr_perp_relIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.HermNbr
theorem _root_.solution (c : O ≃+* O) (cK : K ≃+* K)
    (hcK : ∀ x, cK (algebraMap O K x) = algebraMap O K (c x)) (hc2 : ∀ x, cK (cK x) = x)
    {J : Matrix (Fin r) (Fin r) K} (hJ : J.transpose.map cK = J) {ϖ : O} (hϖ : Irreducible ϖ) [Finite (IsLocalRing.ResidueField O)] {N : ℕ}
    {L : Submodule O (Fin r → K)} (hL : Good cK J ϖ N L) (hN : N ≠ 0)
    (t : Finset (Submodule O (Fin r → K))) (ht : (t : Set _) ⊆ Nbrs cK J ϖ L) :
    t.card * (Nat.card (IsLocalRing.ResidueField O) - 1) ≤
      N * Nat.card (IsLocalRing.ResidueField O) := by
  classical
  letI := Fintype.ofFinite (IsLocalRing.ResidueField O)
  set Wg := (L.map (ϖ • (LinearMap.id : (Fin r → K) →ₗ[O] (Fin r → K)))).toAddSubgroup.addSubgroupOf
    L.toAddSubgroup with hWg
  have hcardW : Nat.card (L.toAddSubgroup ⧸ Wg) = N := hL.2.2
  haveI : Finite (L.toAddSubgroup ⧸ Wg) := Nat.finite_of_card_ne_zero (hcardW ▸ hN)
  letI := Fintype.ofFinite (L.toAddSubgroup ⧸ Wg)
  let rel : Submodule O (Fin r → K) → (L.toAddSubgroup ⧸ Wg) → Prop := fun L' u =>
    ∃ v, IsStep cK J ϖ L v ∧ L' = nb cK J L v ∧ ∃ hw : ϖ • v ∈ L,
      (QuotientAddGroup.mk (⟨ϖ • v, hw⟩ : L.toAddSubgroup) : L.toAddSubgroup ⧸ Wg) = u
  choose lift hlift using IsLocalRing.residue_surjective (R := O)
  have hunit : ∀ a : (IsLocalRing.ResidueField O)ˣ, IsUnit (lift a) := by
    intro a
    by_contra h
    apply a.ne_zero
    rw [← hlift (a : IsLocalRing.ResidueField O)]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h)
  have hm : ∀ L' ∈ t, Nat.card (IsLocalRing.ResidueField O) - 1 ≤
      (Finset.univ.filter (fun u => rel L' u)).card := by
    intro L' hL'
    obtain ⟨v, hs, rfl⟩ := ht hL'
    have hmem : ∀ a : (IsLocalRing.ResidueField O)ˣ, ϖ • (lift a • v) ∈ L := fun a => by
      rw [smul_comm]; exact L.smul_mem _ hs.2.1
    let f : (IsLocalRing.ResidueField O)ˣ → L.toAddSubgroup ⧸ Wg := fun a =>
      QuotientAddGroup.mk (⟨ϖ • (lift a • v), hmem a⟩ : L.toAddSubgroup)
    have hcu : Nat.card (IsLocalRing.ResidueField O) - 1 =
        (Finset.univ : Finset (IsLocalRing.ResidueField O)ˣ).card := by
      rw [Finset.card_univ, Fintype.card_units, Nat.card_eq_fintype_card]
    rw [hcu]
    refine Finset.card_le_card_of_injOn f (fun a _ => ?_) (fun a _ a' _ hf => ?_)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, lift a • v,
        isStep_unit_smul c cK hcK hs (hunit a), (nb_unit_smul c cK hcK (hunit a)).symm,
        hmem a, rfl⟩
    · have h1 := sub_mem_of_mk_eq hϖ (hmem a) (hmem a') hf
      rw [← sub_smul] at h1
      by_contra hne
      have hne' : IsLocalRing.residue O (lift a - lift a') ≠ 0 := by
        rw [map_sub, hlift, hlift, sub_ne_zero]
        exact fun h => hne (Units.ext h)
      have hu : IsUnit (lift a - lift a') := by
        by_contra h
        exact hne' ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h))
      obtain ⟨u, hu⟩ := hu
      apply hs.1
      have := L.smul_mem ((u⁻¹ : Oˣ) : O) h1
      rwa [← hu, smul_smul, Units.inv_mul, one_smul] at this
  have hn : ∀ u ∈ (Finset.univ : Finset (L.toAddSubgroup ⧸ Wg)),
      (t.filter (fun L' => rel L' u)).card ≤ Nat.card (IsLocalRing.ResidueField O) := by
    intro u _
    by_cases hE : t.filter (fun L' => rel L' u) = ∅
    · rw [hE]; simp
    obtain ⟨L0, hL0⟩ := Finset.nonempty_iff_ne_empty.2 hE
    obtain ⟨v0, hs0, -, hw0, hu0⟩ := (Finset.mem_filter.1 hL0).2
    set Wq := (perp cK J L v0).toAddSubgroup.addSubgroupOf L.toAddSubgroup with hWq
    have hcq : Nat.card (L.toAddSubgroup ⧸ Wq) = Nat.card (IsLocalRing.ResidueField O) :=
      perp_relIndex c cK hcK hϖ hL.1 hs0.1 hs0.2.1
    haveI : Finite (L.toAddSubgroup ⧸ Wq) := Nat.finite_of_card_ne_zero (by rw [hcq]; exact Nat.card_pos.ne')
    letI := Fintype.ofFinite (L.toAddSubgroup ⧸ Wq)
    have hch : ∀ L' ∈ t.filter (fun L' => rel L' u), ∃ z : L.toAddSubgroup ⧸ Wq, ∃ v,
        IsStep cK J ϖ L v ∧ L' = nb cK J L v ∧ ∃ h : v - v0 ∈ L,
          z = QuotientAddGroup.mk (⟨v - v0, h⟩ : L.toAddSubgroup) := by
      intro L' hL'
      obtain ⟨v, hs, hLv, hw, hu⟩ := (Finset.mem_filter.1 hL').2
      have h := sub_mem_of_mk_eq hϖ hw hw0 (hu.trans hu0.symm)
      exact ⟨_, v, hs, hLv, h, rfl⟩
    choose! g hg using hch
    have hinj : Set.InjOn g ↑(t.filter (fun L' => rel L' u)) := by
      intro L1 h1 L2 h2 he
      obtain ⟨v1, hs1, e1, hd1, z1⟩ := hg L1 h1
      obtain ⟨v2, hs2, e2, hd2, z2⟩ := hg L2 h2
      rw [z1, z2, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at he
      have hd : v2 - v1 ∈ perp cK J L v0 := by
        have : v2 - v1 = -(v1 - v0) + (v2 - v0) := by abel
        rw [this]; simpa using he
      have p1 := perp_congr hL.1 hd1
      have p2 := perp_congr hL.1 hd2
      rw [e1, e2]
      exact nb_congr (p1.trans p2.symm) (p1 ▸ hd)
    have hle := Finset.card_le_card_of_injOn (s := t.filter (fun L' => rel L' u))
      (t := (Finset.univ : Finset (L.toAddSubgroup ⧸ Wq))) g (fun _ _ => Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_eq_nat_card, hcq] at hle
    exact hle
  have key := Finset.card_mul_le_card_mul rel (s := t) (t := Finset.univ) hm hn
  rw [Finset.card_univ, Fintype.card_eq_nat_card, hcardW] at key
  exact key
end GlobalTheory.HermNbr
