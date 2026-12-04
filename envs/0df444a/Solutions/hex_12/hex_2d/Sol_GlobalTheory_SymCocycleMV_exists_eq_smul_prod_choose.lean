-- Prove2me | solution 1 for GlobalTheory.SymCocycleMV.exists_eq_smul_prod_choose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:42.458528+00:00
-- url     : https://prove2.me/submissions/60b97cdc-e62d-4727-b1ed-227da8021055

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose
import Theorems.hex_e1.hex_a9.Thm_GlobalTheory_SymCocycleMV_prod_choose_single
import Theorems.hex_43.hex_96.Thm_GlobalTheory_SymCocycleMV_eq_zero_of_atoms
import Theorems.hex_52.hex_57.Thm_GlobalTheory_SymCocycleMV_atom_cross
import Theorems.hex_16.hex_7a.Thm_GlobalTheory_SymCocycleMV_atom_line
import Theorems.hex_ed.hex_85.Thm_GlobalTheory_SymCocycleMV_exists_smul_eq
import Theorems.hex_ed.hex_5b.Thm_GlobalTheory_SymCocycleMV_sub_isSym
import Theorems.hex_a7.hex_e9.Thm_GlobalTheory_SymCocycleMV_sub_isRel
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymCocycleMV
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M] {d : ℕ}
namespace GlobalTheory.SymCocycleMV
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M],
    (∀ m : M, ∃ m', p • m' = m) → (∀ n : ℕ, Nat.Coprime n p → Function.Bijective fun m : M => n • m) →
    ∀ (d : ℕ) (n : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → M), (∀ a, a ≤ n → c a = c (n - a)) →
    (∀ a b, a ≠ 0 → b ≠ 0 → a + b ≤ n → a + b ≠ n →
      (∏ i, Nat.choose ((a + b : Fin d →₀ ℕ) i) (a i)) • c (a + b) =
        (∏ i, Nat.choose ((n - a : Fin d →₀ ℕ) i) (b i)) • c a) →
    ∃ g : M, ∀ a, a ≤ n → a ≠ 0 → a ≠ n → c a = (∏ i, Nat.choose (n i) (a i)) • g := by
  intro p _ M _ hdiv hu d n c hsym hrel
  have hp : p.Prime := Fact.out
  have hps : ∀ j, 0 < p ^ j := fun j => pow_pos hp.pos j

  have mk : ∀ i0 j0, p ^ j0 ≤ n i0 → ∃ g : M,
      (fun a => c a - (∏ i, (n i).choose (a i)) • g) (Finsupp.single i0 (p ^ j0)) = 0 := by
    intro i0 j0 hj0
    obtain ⟨g, hg⟩ := exists_smul_eq hdiv hu ((n i0).choose (p ^ j0)) (Nat.choose_pos hj0)
      (c (Finsupp.single i0 (p ^ j0)))
    exact ⟨g, by simp only; rw [prod_choose_single, hg, sub_self]⟩
  have fin : ∀ g : M, (∀ a, a ≤ n → a ≠ 0 → a ≠ n → c a - (∏ i, (n i).choose (a i)) • g = 0) →
      ∃ g : M, ∀ a, a ≤ n → a ≠ 0 → a ≠ n → c a = (∏ i, Nat.choose (n i) (a i)) • g :=
    fun g h => ⟨g, fun a h1 h2 h3 => sub_eq_zero.1 (h a h1 h2 h3)⟩
  have hsym' := fun g => sub_isSym n c g hsym
  have hrel' := fun g => sub_isRel n c g hrel
  by_cases hA : ∃ i0 i1, i0 ≠ i1 ∧ n i0 ≠ 0 ∧ n i1 ≠ 0
  · obtain ⟨i0, i1, hne, h0, h1⟩ := hA
    obtain ⟨s, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.one_lt.ne'
    obtain ⟨s1, m1, hm1, he1⟩ := Nat.exists_eq_pow_mul_and_not_dvd h1 p hp.one_lt.ne'
    have hs : p ^ s ≤ n i0 := by
      rw [he]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact h0 he))
    have hs1 : p ^ s1 ≤ n i1 := by
      rw [he1]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; simp at he1; exact h1 he1))
    obtain ⟨g, hg⟩ := mk i0 s hs
    refine fin g (eq_zero_of_atoms n _ hu (hrel' g) ?_)
    have hc1 := atom_cross n _ hu (hrel' g) (hsym' g) i0 s
      (by rw [he, Nat.mul_div_cancel_left _ (hps s)]; exact hm) hs hg
    intro i j hj _
    by_cases hi : i = i0
    · subst hi
      exact atom_cross n _ hu (hrel' g) (hsym' g) i1 s1
        (by rw [he1, Nat.mul_div_cancel_left _ (hps s1)]; exact hm1) hs1 (hc1 i1 s1 (Ne.symm hne) hs1) i j hne hj
    · exact hc1 i j hi hj
  · push_neg at hA
    by_cases h2 : ∃ i0, 2 ≤ n i0
    · obtain ⟨i0, hN2⟩ := h2
      have hz : ∀ k, k ≠ i0 → n k = 0 := fun k hk => hA i0 k (Ne.symm hk) (by omega)
      obtain ⟨r, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n i0 ≠ 0) p hp.one_lt.ne'
      obtain ⟨s, K, hN, hK, hK'⟩ : ∃ s K, n i0 = p ^ s * K ∧ 2 ≤ K ∧
          (∀ j, s < j → p ^ j < n i0 → ¬ p ∣ (n i0 - p ^ j) / p ^ s) := by
        by_cases hm1 : m = 1
        · subst hm1
          rw [mul_one] at he
          have hr : 0 < r := by
            rcases Nat.eq_zero_or_pos r with h | h
            · subst h; simp at he; omega
            · exact h
          refine ⟨r - 1, p, ?_, hp.two_le, ?_⟩
          · rw [he, ← pow_succ]; congr 1; omega
          · intro j hj hlt
            exfalso
            have : p ^ r ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
            omega
        · have hm0 : m ≠ 0 := by rintro rfl; simp at he; omega
          refine ⟨r, m, he, by omega, ?_⟩
          intro j hj hlt
          have ej : p ^ j = p ^ r * p ^ (j - r) := by rw [← pow_add]; congr 1; omega
          rw [he, ej] at hlt ⊢
          have hlt' : p ^ (j - r) < m := Nat.lt_of_mul_lt_mul_left hlt
          rw [← Nat.mul_sub, Nat.mul_div_cancel_left _ (hps r)]
          intro hd
          apply hm
          have h3 := Nat.dvd_add hd (dvd_pow_self p (by omega : j - r ≠ 0))
          rwa [Nat.sub_add_cancel hlt'.le] at h3
      have hsle : p ^ s ≤ n i0 := by rw [hN]; exact Nat.le_mul_of_pos_right _ (by omega)
      obtain ⟨g, hg⟩ := mk i0 s hsle
      refine fin g (eq_zero_of_atoms n _ hu (hrel' g) ?_)
      intro i j hj hne
      have hi : i = i0 := by
        by_contra hi; rw [hz i hi] at hj; exact absurd hj (by have := hps j; omega)
      subst hi
      refine atom_line n _ hu (hrel' g) (hsym' g) i s K hN hK hK' hg j ?_
      rcases Nat.lt_or_ge (p ^ j) (n i) with h | h
      · exact h
      · exfalso; apply hne
        ext k
        by_cases hk : k = i
        · subst hk; simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_apply, if_neg (Ne.symm hk), hz k hk]
    · push_neg at h2
      refine fin 0 ?_
      intro a han ha0 han'
      exfalso
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra h; push_neg at h; exact ha0 (Finsupp.ext fun i => by simp [h i])
      apply han'
      ext k
      have hak := Finsupp.le_def.1 han k
      have hai := Finsupp.le_def.1 han i
      have h2i := h2 i
      by_cases hk : k = i
      · subst hk; omega
      · have := hA i k (Ne.symm hk) (by omega)
        omega
end GlobalTheory.SymCocycleMV
