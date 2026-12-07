-- Prove2me | solution 1 for PositivityTheory.KCo.section_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:07.313005+00:00
-- url     : https://prove2.me/submissions/79517239-cc18-4e5f-b1f8-fd8b26aff03b

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_d5.hex_5b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_SiegelCompactSupport_ExistsRouteDatumTranslationCombinationGoodPlace
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Theorems.hex_02.hex_b1.Thm_PositivityTheory_KCo_modu_single
import Theorems.hex_41.hex_77.Thm_PositivityTheory_KCo_norm_eq
import Theorems.hex_14.hex_2e.Thm_PositivityTheory_KCo_eq_locIdele
import Theorems.hex_8b.hex_22.Thm_PositivityTheory_KCo_usm_chrW
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6e.hex_87.Thm_GlobalTheory_AdelicU_comp_conj_conj
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_1e.hex_4b.Thm_GlobalTheory_LFun_eq_locIdele
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c5.hex_43.Thm_PositivityTheory_Member_ZakTransform_AE_ext
import Theorems.hex_7e.hex_1b.Thm_PositivityTheory_Member_ZakTransform_at_iff
import Theorems.hex_64.hex_7a.Thm_PositivityTheory_Member_ZakTransform_ep_mul
import Theorems.hex_8d.hex_2c.Thm_PositivityTheory_Member_ZakTransform_ep_smul
import Theorems.hex_d5.hex_a3.Thm_PositivityTheory_Member_ZakTransform_ev_trace
import Theorems.hex_81.hex_52.Thm_PositivityTheory_Member_ZakTransform_piW_cA
import Theorems.hex_8b.hex_97.Thm_PositivityTheory_Member_ZakTransform_piW_inc
import Theorems.hex_01.hex_b0.Thm_PositivityTheory_Member_ZakTransform_piW_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.Member.ZakTransform MeasureTheory Topology
open GlobalTheory.EmbChart (tensAt compFin_tensAt tensAt_mul_right tensAt_tmul)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
namespace PositivityTheory.KCo
theorem _root_.solution : SecSt := by
  intro F E _ _ _ _ _ σ h v t
  refine ⟨⟨fun x => tensAt E v ((splitAlgEquiv h t).symm x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun χ hχ => usm_chrW t hχ.1⟩
  · intro x
    rw [at_iff, ep_smul, compFin_tensAt]
  · intro x
    change splitProj t (compFin F E v (tensAt E v _)) = _
    rw [compFin_tensAt, splitProj_symm]
  · intro x
    change splitProj (t.comp σ) (compFin F E v (tensAt E v _)) = _
    rw [compFin_tensAt, splitProj_comp_symm]
  · intro z hz h1 h2
    refine AE_ext h t ?_ (h1.trans (map_zero _).symm) (h2.trans (map_zero _).symm)
    rw [sub_smul, one_smul, (at_iff _).1 hz, sub_self, smul_zero]
  · intro z
    exact ⟨piW_cA t z, by rw [piW_cA, comp_conj_conj h]⟩
  · intro z hz u hu
    rw [← map_smul, hz u hu, map_zero]
  · exact fun a z => ⟨piW_smul _ a z, piW_smul _ a z⟩
  · exact fun x => ⟨piW_inc _ x, piW_inc _ x⟩
  · intro z hz
    rw [← ev_trace h t, ← (at_iff _).1 hz, map_smul, smul_eq_mul, ep_mul]
    exact congrArg (sgl v) (evalV_singleFin_self v _).symm
  · intro z x hz h1 h2
    refine ⟨fun χ => ?_, modu_single _ x (norm_eq h t hz h1 h2)⟩
    rw [eq_locIdele h t hz h1 h2]
    rfl
end PositivityTheory.KCo
