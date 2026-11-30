-- Prove2me | solution 1 for GlobalTheory.HermNbr.step_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:53:03.225457+00:00
-- url     : https://prove2.me/submissions/14790a2f-f245-470b-923d-a97f349c00ad

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Theorems.hex_4b.hex_7f.Thm_GlobalTheory_HermNbr_good_nb
import Theorems.hex_fb.hex_77.Thm_GlobalTheory_HermNbr_mem_nb
import Theorems.hex_19.hex_57.Thm_GlobalTheory_HermNbr_mem_perp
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
    {L Λ : Submodule O (Fin r → K)} (hL : Good cK J ϖ N L) (hΛ : Good cK J ϖ N Λ) (hne : L ≠ Λ)
    (hi : Λ.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0) :
    ∃ L' ∈ Nbrs cK J ϖ L, Good cK J ϖ N L' ∧ Λ.toAddSubgroup.relIndex L'.toAddSubgroup ≠ 0 ∧
      Nat.card (IsLocalRing.ResidueField O) * Λ.toAddSubgroup.relIndex L'.toAddSubgroup ≤
        Λ.toAddSubgroup.relIndex L.toAddSubgroup := by
  classical
  have hnle : ¬ Λ ≤ L := by
    intro hle
    apply hne
    refine le_antisymm (fun x hx => (hΛ.1 x).2 fun y hy => (hL.1 x).1 hx y (hle hy)) hle
  obtain ⟨x, hxΛ, hxL⟩ := Set.not_subset.1 hnle
  have hex : ∃ k : ℕ, (ϖ ^ k) • x ∈ L := hL.2.1 x
  set k0 := Nat.find hex with hk0
  have hk0m : (ϖ ^ k0) • x ∈ L := Nat.find_spec hex
  have hk0pos : k0 ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_smul] at hk0m
    exact hxL hk0m
  set v := (ϖ ^ (k0 - 1)) • x with hvdef
  have hvΛ : v ∈ Λ := Λ.smul_mem _ hxΛ
  have hvL : v ∉ L := Nat.find_min hex (by omega : k0 - 1 < k0)
  have hwL : ϖ • v ∈ L := by
    rw [hvdef, smul_smul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0pos)]
    exact hk0m
  have hvv := (hΛ.1 v).1 hvΛ v hvΛ
  have hstep : IsStep cK J ϖ L v := ⟨hvL, hwL, hvv⟩
  have hgood := good_nb c cK hcK hc2 hJ hϖ hL hstep
  refine ⟨nb cK J L v, ⟨v, hstep, rfl⟩, hgood, ?_⟩

  set Q := Nat.card (IsLocalRing.ResidueField O)
  have hQ := perp_relIndex c cK hcK hϖ hL.1 hvL hwL
  set Ag := Λ.toAddSubgroup
  set large₂ := L.toAddSubgroup
  set L'g := (nb cK J L v).toAddSubgroup
  set Mpg := (perp cK J L v).toAddSubgroup
  set Mg := large₂ ⊓ Ag
  set Ng := Mg ⊔ (Submodule.span O {v}).toAddSubgroup
  have hMMp : Mg ≤ Mpg := fun y hy => mem_perp.2 ⟨hy.1, (hΛ.1 v).1 hvΛ y hy.2⟩
  have hMpL : Mpg ≤ large₂ := fun y hy => (mem_perp.1 hy).1
  have hMN : Mg ≤ Ng := le_sup_left
  have hspanΛ : (Submodule.span O {v}).toAddSubgroup ≤ Ag := by
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact Λ.smul_mem a hvΛ
  have hNA : Ng ≤ Ag := sup_le (fun y hy => hy.2) hspanΛ
  have hL'eq : L'g = Mpg ⊔ Ng := by
    apply le_antisymm
    · intro y hy
      obtain ⟨m, hm, a, rfl⟩ := mem_nb.1 hy
      exact AddSubgroup.add_mem_sup hm
        (AddSubgroup.mem_sup_right (Submodule.mem_span_singleton.2 ⟨a, rfl⟩))
    · refine sup_le (fun y hy => mem_nb.2 ⟨y, hy, 0, by simp⟩) (sup_le ?_ ?_)
      · intro y hy
        exact mem_nb.2 ⟨y, hMMp hy, 0, by simp⟩
      · intro y hy
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
        exact mem_nb.2 ⟨0, (perp cK J L v).zero_mem, a, by simp⟩
  have d1 : Ag.relIndex L'g ∣ Ng.relIndex L'g := AddSubgroup.relIndex_dvd_of_le_left (L := L'g) hNA
  have e1 : Ng.relIndex L'g = Ng.relIndex Mpg := by
    rw [hL'eq]; exact AddSubgroup.relIndex_sup_right (H := Mpg) (K := Ng)
  have d2 : Ng.relIndex Mpg ∣ Mg.relIndex Mpg := AddSubgroup.relIndex_dvd_of_le_left (L := Mpg) hMN
  have e2 : Ag.relIndex large₂ = Mg.relIndex Mpg * Q := by
    rw [← AddSubgroup.inf_relIndex_right, inf_comm, show Q = Mpg.relIndex large₂ from hQ.symm]
    exact (AddSubgroup.relIndex_mul_relIndex _ _ _ hMMp hMpL).symm
  rw [e1] at d1
  have d := dvd_trans d1 d2
  have hm0 : Mg.relIndex Mpg ≠ 0 := by
    intro h0; rw [e2, h0, zero_mul] at hi; exact hi rfl
  have ha0 : Ag.relIndex L'g ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at d; exact hm0 d
  refine ⟨ha0, ?_⟩
  rw [e2, mul_comm (Mg.relIndex Mpg)]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) d)
end GlobalTheory.HermNbr
