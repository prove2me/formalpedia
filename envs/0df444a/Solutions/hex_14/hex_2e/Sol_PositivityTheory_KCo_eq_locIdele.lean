-- Prove2me | solution 1 for PositivityTheory.KCo.eq_locIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:09:49.206485+00:00
-- url     : https://prove2.me/submissions/98bf3d06-c666-4c1e-a2c9-5a6a42103f08

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_d5.hex_5b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_SiegelCompactSupport_ExistsRouteDatumTranslationCombinationGoodPlace
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Theorems.hex_3a.hex_5b.Thm_PositivityTheory_KCo_off_of_at
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_7a.hex_13.Thm_GlobalTheory_AdelicU_eq_or_eq_comp_conj
import Theorems.hex_6b.hex_ab.Thm_GlobalTheory_AdelicU_existsUnique_splitPrime_eq
import Theorems.hex_ba.hex_15.Thm_GlobalTheory_AdelicU_splitPrime_under
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b7.hex_2b.Thm_GlobalTheory_LFun_SplitChart_toCompl_eq
import Theorems.hex_67.hex_2e.Thm_GlobalTheory_LFun_ideleAt_eq_prod_locIdele
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_8d.hex_2c.Thm_PositivityTheory_Member_ZakTransform_ep_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
theorem _root_.solution (h : IsCMExt F E σ) (t : E →ₐ[F] Fv F v) {z : (AE F E)ˣ} {x : (Fv F v)ˣ} (hz : At (evFin F v) ((z : AE F E) - 1))
    (h1 : piW t z = x) (h2 : piW (t.comp σ) z = 1) :
    z = locIdele F (splitPrime t) (Units.map (complMap (splitPrime_under t)).toMonoidHom x) := by
  classical
  let y : (Fv F v ⊗[F] E)ˣ := Units.map (compFin F E v).toMonoidHom z
  have e1 : z = GlobalTheory.Doubling.ideleAt F E v y := Units.ext (by
    change (z : AE F E) = 1 - tensAt E v 1 + tensAt E v (compFin F E v z)
    have o := off_of_at hz
    rw [← ep_smul, ← map_one (compFin F E v), ← ep_smul]
    rw [sub_smul, sub_smul, one_smul, one_smul] at o
    rw [← o, sub_add_cancel])
  rw [e1, ideleAt_eq_prod_locIdele]
  have hm : splitPrime t ∈ (Formalism.L2.Host.finite_aboveF (L := E) F v).toFinset :=
    (Formalism.L2.Host.finite_aboveF (L := E) F v).mem_toFinset.2 (splitPrime_under t)
  rw [Finset.prod_eq_single_of_mem ⟨splitPrime t, hm⟩ (Finset.mem_attach _ _)]
  · congr 1
    exact Units.ext ((ConjPlace.toCompl_eq h _ rfl _).trans (congrArg _ h1))
  · rintro ⟨w, hw⟩ - hb
    have hne : w ≠ splitPrime t := fun e => hb (Subtype.ext e)
    have hw' := (Formalism.L2.Host.finite_aboveF (L := E) F v).mem_toFinset.1 hw
    obtain ⟨ρ, hρ, -⟩ := existsUnique_splitPrime_eq h hne hw' (splitPrime_under t)
    obtain rfl : ρ = t.comp σ := (eq_or_eq_comp_conj h t ρ).resolve_left fun k => hne (hρ.symm.trans (k ▸ rfl))
    rw [← map_one (locIdele F w)]
    congr 1
    exact Units.ext ((ConjPlace.toCompl_eq h _ hρ _).trans ((congrArg _ h2).trans (map_one _)))
end PositivityTheory.KCo
