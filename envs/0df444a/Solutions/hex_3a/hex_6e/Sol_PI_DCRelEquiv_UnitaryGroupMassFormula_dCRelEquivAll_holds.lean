-- Prove2me | solution 1 for PI.DCRelEquiv.UnitaryGroupMassFormula.dCRelEquivAll_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:05:51.498832+00:00
-- url     : https://prove2.me/submissions/84412d56-e47b-4090-9168-01558e87dc02

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Theorems.hex_85.hex_f6.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_autLam_mul
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_ec.hex_cf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_mul
import Theorems.hex_28.hex_88.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nLamConj_holds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0c.hex_c5.Thm_Formalism_L2_SG_TermDef_one_mem_NLam
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
noncomputable section
open scoped Classical
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
namespace PI.DCRelEquiv.UnitaryGroupMassFormula
theorem _root_.solution : DCRelEquivAll := by
  intro E _ _ _ S r T T' Λ F
  have hC := nLamConj_holds
  unfold NLamConj at hC
  refine ⟨fun F₁ => ?_, fun {F₁ F₂} h => ?_, fun {F₁ F₂ F₃} h₁ h₂ => ?_⟩
  · unfold DCRel
    exact ⟨1, one_mem_NLam (Λ := Λ) F, 1, one_mem_NLam (Λ := Λ) F₁, fun a => rfl, rfl⟩
  · obtain ⟨n, hn, m, hm, hfr, hz⟩ := h
    obtain ⟨hnA, -, -⟩ := id hn
    obtain ⟨hmA, -, -⟩ := id hm
    have hg : IsAutLam S Λ (n * m) := autLam_mul hnA hmA
    have hfr' : ∀ a, frame F₂ a = (n * m) (frame F₁ a) := fun a => hfr a
    have hm' : n * m⁻¹ * n⁻¹ ∈ NLam Λ F₂ := by
      rw [hC E S r T' Λ F₁ F₂ (n * m) hg hfr' (n * m⁻¹ * n⁻¹)]
      have e : (n * m)⁻¹ * (n * m⁻¹ * n⁻¹) * (n * m) = m⁻¹ := by group
      rw [e]
      exact nlam_inv hm
    unfold DCRel
    refine ⟨n⁻¹, nlam_inv hn, n * m⁻¹ * n⁻¹, hm', fun a => ?_, ?_⟩
    · rw [hfr a]
      show frame F₁ a = n.symm (n (m.symm (n.symm (n (m (frame F₁ a))))))
      simp only [LinearEquiv.symm_apply_apply]
    · rw [hz]
      show F₁.zt = n.symm (n (m.symm (n.symm (n (m F₁.zt)))))
      simp only [LinearEquiv.symm_apply_apply]
  · obtain ⟨n₁, hn₁, m₁, hm₁, hfr₁, hz₁⟩ := h₁
    obtain ⟨n₂, hn₂, m₂, hm₂, hfr₂, hz₂⟩ := h₂
    obtain ⟨hnA, -, -⟩ := id hn₁
    obtain ⟨hmA, -, -⟩ := id hm₁
    have hg : IsAutLam S Λ (n₁ * m₁) := autLam_mul hnA hmA
    have hfr' : ∀ a, frame F₂ a = (n₁ * m₁) (frame F₁ a) := fun a => hfr₁ a
    have hm'' : (n₁ * m₁)⁻¹ * m₂ * (n₁ * m₁) ∈ NLam Λ F₁ :=
      (hC E S r T' Λ F₁ F₂ (n₁ * m₁) hg hfr' m₂).mp hm₂
    unfold DCRel
    refine ⟨n₂ * n₁, nlam_mul hn₂ hn₁, m₁ * ((n₁ * m₁)⁻¹ * m₂ * (n₁ * m₁)), nlam_mul hm₁ hm'',
      fun a => ?_, ?_⟩
    · rw [hfr₂ a, hfr₁ a]
      show n₂ (m₂ (n₁ (m₁ (frame F₁ a)))) =
        n₂ (n₁ (m₁ (m₁.symm (n₁.symm (m₂ (n₁ (m₁ (frame F₁ a))))))))
      simp only [LinearEquiv.apply_symm_apply]
    · rw [hz₂, hz₁]
      show n₂ (m₂ (n₁ (m₁ F₁.zt))) = n₂ (n₁ (m₁ (m₁.symm (n₁.symm (m₂ (n₁ (m₁ F₁.zt)))))))
      simp only [LinearEquiv.apply_symm_apply]
end PI.DCRelEquiv.UnitaryGroupMassFormula
