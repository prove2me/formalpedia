-- Prove2me | solution 1 for GlobalTheory.CharFlag.main_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:33:24.174224+00:00
-- url     : https://prove2.me/submissions/a7cdf1e4-bf7f-4933-98a7-c907673959a6

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
import Theorems.hex_ab.hex_66.Thm_GlobalTheory_CharFlag_HasCharFlag_perm
import Theorems.hex_12.hex_fb.Thm_GlobalTheory_CharFlag_hasCharFlag_zero
import Theorems.hex_d3.hex_64.Thm_GlobalTheory_CharFlag_stab_span
import Theorems.hex_31.hex_fa.Thm_GlobalTheory_CharFlag_charpoly_line
import Theorems.hex_b4.hex_a0.Thm_GlobalTheory_CharFlag_charpoly_split
import Theorems.hex_c4.hex_d8.Thm_GlobalTheory_CharFlag_lift_quot
import Theorems.hex_d9.hex_af.Thm_GlobalTheory_CharFlag_lift_line
import Theorems.hex_ca.hex_62.Thm_GlobalTheory_CharFlag_bn_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
namespace GlobalTheory.CharFlag
theorem _root_.solution : ∀ (d : ℕ) {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V],
    Module.finrank k V = d → ∀ (π : Representation k Γ V) {t : ℕ} (ψ : Fin t → Γ →* kˣ) {A : Type}
    [AddCommGroup A] [Module k A] [FiniteDimensional k A] (α : Representation k Γ A),
    (∀ g, LinearMap.charpoly (π g) = LinearMap.charpoly (α g) * ∏ s, (X - C ((ψ s g : kˣ) : k))) →
    HasCharFlag π ψ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ hd π t ψ A _ _ _ α h
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact hasCharFlag_zero π ψ
  have hdeg := congrArg natDegree (h 1)
  rw [LinearMap.charpoly_natDegree, (LinearMap.charpoly_monic _).natDegree_mul
    (monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _), LinearMap.charpoly_natDegree,
    natDegree_prod_of_monic _ _ (fun s _ => monic_X_sub_C _)] at hdeg
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hdeg
  by_cases hev : ∃ s, ∃ x : V, x ≠ 0 ∧ ∀ g, π g x = ((ψ s g : kˣ) : k) • x
  · obtain ⟨s, x, hx0, hx⟩ := hev
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hS := stab_span π x (fun g => ((ψ s g : kˣ) : k)) hx
    let e : Fin (t' + 1) ≃ Fin (t' + 1) := Equiv.swap 0 s
    refine HasCharFlag.perm ψ e ?_
    rw [← Fin.cons_self_tail (ψ ∘ e)]
    have he0 : (ψ ∘ e) 0 = ψ s := by simp [e]
    rw [he0]
    refine lift_line π x (ψ s) hx0 hx hS _ ?_
    have hfr : Module.finrank k (V ⧸ Submodule.span k {x}) < d := by
      have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span k {x})
      rw [finrank_span_singleton hx0] at h1
      omega
    refine ih _ hfr rfl _ _ α fun g => ?_
    apply mul_left_cancel₀ (X_sub_C_ne_zero ((ψ s g : kˣ) : k))
    have h1 := charpoly_split π _ hS g
    rw [charpoly_line π x hx0 _ g (hx g) hS] at h1
    rw [← h1, h g,
      ← Equiv.prod_comp e (fun s' => (X - C ((ψ s' g : kˣ) : k))), Fin.prod_univ_succ]
    simp only [Fin.tail, Function.comp_apply]
    have : e 0 = s := by simp [e]
    rw [this]
    ring
  · have hV : (⊥ : Submodule k V) ≠ ⊤ := by
      intro hb
      have : Module.finrank k V = 0 := by
        rw [← finrank_top k V, ← hb, finrank_bot]
      omega
    obtain ⟨S, ⟨hS0, hS⟩, hmin⟩ := (wellFounded_lt (α := Submodule k V)).has_min
      {S | S ≠ ⊥ ∧ Stab π S} ⟨⊤, hV.symm, fun _ _ _ => trivial⟩
    have hmin' : ∀ S' : Submodule k V, S' ≤ S → Stab π S' → S' = ⊥ ∨ S' = S := by
      intro S' hle hst
      by_cases hb : S' = ⊥
      · exact Or.inl hb
      · exact Or.inr (by
          by_contra hne
          exact hmin S' ⟨hb, hst⟩ (lt_of_le_of_ne hle hne))
    obtain ⟨B, _, _, _, β, hβ⟩ := bn_step π α ψ S hS hS0 hmin'
      (fun s x _ hx => by
        by_contra hx0
        exact hev ⟨s, x, hx0, hx⟩) h
    refine lift_quot π S hS ψ ?_
    have hfr : Module.finrank k (V ⧸ S) < d := by
      have h1 := Submodule.finrank_quotient_add_finrank S
      have h2 : 0 < Module.finrank k S := Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hS0)
      omega
    refine ih _ hfr rfl _ _ β fun g => ?_
    apply mul_left_cancel₀ (LinearMap.charpoly_monic (subRep π S hS g)).ne_zero
    rw [← charpoly_split, h g, hβ g, mul_assoc]
end GlobalTheory.CharFlag
