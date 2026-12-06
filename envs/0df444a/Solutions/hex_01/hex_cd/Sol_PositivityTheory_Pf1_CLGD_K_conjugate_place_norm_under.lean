-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.conjugate_place_norm_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:53:22.742952+00:00
-- url     : https://prove2.me/submissions/73eb7760-8ed7-499a-a45b-3f147bff1579

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Definitions.hex_92.hex_a7.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ThetaTwPf
import Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_94.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_ConjugatePlaceNorm
import Theorems.hex_65.hex_e1.Thm_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_satFlip
import Theorems.hex_16.hex_2d.Thm_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_under_conjSrc
import Theorems.hex_d4.hex_98.Thm_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_normV_conjSrc
import Theorems.hex_21.hex_d2.Thm_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_exists_normV_under
import Theorems.hex_99.hex_71.Thm_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_hasSat_conj
import Theorems.hex_ca.hex_b7.Thm_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_map_inv_pow
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_1c.hex_c0.Thm_GlobalTheory_CuspRep_ParLaws_hasInfChar_infChar
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c6.hex_7a.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_unique
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_bc.hex_01.Thm_PositivityTheory_NCmp_isCsd_of_sat
import Theorems.hex_c6.hex_4f.Thm_PositivityTheory_NCmp_thetaTw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open ConjugatePlaceNorm
namespace PositivityTheory.Pf1.CLGD.K
theorem _root_.solution : InfinitePlaceStep := by
  intro hJ E Ω _ _ _ _ _ _ a ha π X P
  refine ⟨fun hc hP => ?_, fun hr hi => ?_⟩
  · have hP' := ((conjSrc_injective (PositivityTheory.NCmp.cc X.M)).tendsto_cofinite).eventually hP
    refine PositivityTheory.NCmp.isCsd_of_sat satFlip PositivityTheory.NCmp.thetaTw hJ ha (CG.mk P) ((hP.and hP').mono ?_)
    rintro w ⟨h1, h2⟩
    obtain ⟨f, hf⟩ := exists_normV_under (E := E) w
    obtain ⟨B, hB, hPB⟩ := h1 f hf
    have hf' : normV (conjSrc (PositivityTheory.NCmp.cc X.M) w) =
        normV ((conjSrc (PositivityTheory.NCmp.cc X.M) w).under (𝓞 E)) ^ f := by
      rw [under_conjSrc, normV_conjSrc, normV_conjSrc, hf]
    obtain ⟨B', hB', hPB'⟩ := h2 f hf'
    rw [under_conjSrc] at hB'
    have e : B' = B.map (·⁻¹) := CG.HasSat.unique hB' (hasSat_conj π hc _ B hB)
    refine ⟨B.map (· ^ f), hPB, ?_⟩
    rw [← map_inv_pow, ← e]
    exact hPB'
  · refine (GlobalTheory.CuspRep.CG.isRegAlg_iff _).2 fun τ => ?_
    have h1 := hi τ _ (GlobalTheory.CuspRep.ParLaws.hasInfChar_infChar (CG.mk π) (τ.comp (algebraMap E X.M)))
    have e : (CG.mk P).infChar τ = (CG.mk π).infChar (τ.comp (algebraMap E X.M)) :=
      CG.HasInfChar.infChar_eq (π := CG.mk P) h1
    rw [e]
    exact hr _
end PositivityTheory.Pf1.CLGD.K
