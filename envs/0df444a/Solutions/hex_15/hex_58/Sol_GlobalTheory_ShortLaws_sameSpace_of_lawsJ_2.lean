-- Prove2me | solution 2 for GlobalTheory.ShortLaws.sameSpace_of_lawsJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:45:11.97666+00:00
-- url     : https://prove2.me/submissions/dbd593fd-ea89-4eeb-9fb0-291c648efc94

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_BetaExistsOfNeOne
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortValTotOfPinned
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_52.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCharacter
import Definitions.hex_77.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitCOfFiniteCharacter
import Definitions.hex_9c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaSeriesDominantWeightIsCuspFormStatement
import Definitions.hex_e4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsLeSpanShortThetaSeriesStatement
import Definitions.hex_1c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruenceStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_40.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SameSpaceOfLawsJ
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta
open GlobalTheory GlobalTheory.ShortLaws
namespace GlobalTheory.ShortLaws
theorem _root_.solution {D : D7} (J : CoreJ D) (T : Top D) (hJ : LawsJ J) (hT : T.toCore = J.toCore) :
    ∀ j, InR D j → ∀ k k', ((T.U j T.σ₀).X k).Gm = ((T.U j T.σ₀).X k').Gm ∧
      ((T.U j T.σ₀).X k).ξ0 = ((T.U j T.σ₀).X k').ξ0 := by
  have key : ∀ C : Core D, C = J.toCore → ∀ j, InR D j → ∀ k k', ((C.U j C.σ₀).X k).Gm = ((C.U j C.σ₀).X k').Gm ∧
      ((C.U j C.σ₀).X k).ξ0 = ((C.U j C.σ₀).X k').ξ0 := by
    rintro C rfl j hj k k'
    obtain ⟨hr, hm⟩ := hJ.modelW j hj J.toCore.σ₀ J.toCore.good_σ₀
    exact ⟨(hm k).1.trans (hm k').1.symm, (hm k).2.trans (hm k').2.symm⟩
  exact key _ hT
end GlobalTheory.ShortLaws
