-- Prove2me | solution 1 for RootFieldNumerics.global_model_real_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:07.132355+00:00
-- url     : https://prove2.me/submissions/7089f920-5676-46bd-afcc-29296a662437

import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_df.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_ContAtOfHoloOn
import Definitions.hex_e4.hex_a6.Def_Development_WeilBound_CoreStatements_FlagImmersions_AnalyticAtAeval
import Definitions.hex_00.hex_0f.Def_Development_WeilBound_CoreStatements_FlagImmersions_HasPerConj
import Definitions.hex_06.hex_78.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsModelOfEq
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
import Definitions.hex_2b.hex_58.Def_Development_WeilBound_CoreStatements_FlagImmersions_PerCoord
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
import Definitions.hex_0c.hex_42.Def_Development_WeilBound_CoreStatements_FlagImmersions_RankLem
import Definitions.hex_62.hex_95.Def_Development_WeilBound_CoreStatements_FlagImmersions_EqZeroOfTri
import Definitions.hex_c1.hex_ed.Def_Development_WeilBound_CoreStatements_FlagImmersions_GenRigidOf
import Definitions.hex_9e.hex_82.Def_Development_WeilBound_CoreStatements_FlagImmersions_CountableBall
import Definitions.hex_0f.hex_9b.Def_Development_WeilBound_CoreStatements_FlagImmersions_CoordsOrbit
import Definitions.hex_0a.hex_0b.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsHolToOfLocal
import Definitions.hex_bf.hex_e1.Def_Development_WeilBound_CoreStatements_FlagImmersions_Imports
import Definitions.hex_31.hex_cd.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagImmersion
import Definitions.hex_36.hex_5a.Def_Development_WeilBound_CoreStatements_FlagImmersions_GlobalModelRealTower
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_7c.Thm_GlobalTheory_ArcTransport_transport
import Theorems.hex_d3.hex_00.Thm_GlobalTheory_EquivDesc_descend
import Theorems.hex_4d.hex_09.Thm_GlobalTheory_Ex_TorsDesc_descend
import Theorems.hex_29.hex_05.Thm_GlobalTheory_OneBasis_ShortSum_transport
import Theorems.hex_08.hex_52.Thm_GlobalTheory_PureType_IsHomFamily_descend
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_SecMove_transport
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_9e.hex_aa.Thm_GlobalTheory_ZH_TwSec_Cob_descend
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend
import Theorems.hex_d6.hex_c3.Thm_RootFieldNumerics_Un_unif_of
import Theorems.hex_f3.hex_65.Thm_RootFieldNumerics_biholo_of
import Theorems.hex_6d.hex_2f.Thm_RootFieldNumerics_countGen_of
import Theorems.hex_41.hex_66.Thm_RootFieldNumerics_descend
import Theorems.hex_1c.hex_51.Thm_RootFieldNumerics_flagImm_of
import Theorems.hex_b0.hex_50.Thm_RootFieldNumerics_frameVals
import Theorems.hex_79.hex_ee.Thm_RootFieldNumerics_genRigid_of
import Theorems.hex_b7.hex_d6.Thm_RootFieldNumerics_locPer
import Theorems.hex_e9.hex_67.Thm_RootFieldNumerics_matStep
import Theorems.hex_f7.hex_a4.Thm_RootFieldNumerics_perCoord
import Theorems.hex_e6.hex_62.Thm_RootFieldNumerics_perMat_of
import Theorems.hex_ad.hex_65.Thm_RootFieldNumerics_potLoc
import Theorems.hex_57.hex_3c.Thm_RootFieldNumerics_ptsFam
import Theorems.hex_30.hex_b9.Thm_RootFieldNumerics_rankLem
import Theorems.hex_28.hex_f3.Thm_RootFieldNumerics_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (ComponentData ComponentSetting degMu ArLimExists slX)
namespace RootFieldNumerics
theorem _root_.solution : Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) [DecidableEq (CMType H)] (T : RootTower (CMType H) (D.p + D.q)) (o : GoodOrigin Y T) (II : IntersectionSystem), IsGlobal Xo l c Y → o.Extra → IsFullIntersectionSystem II → 1 ≤ D.p → 1 ≤ D.q → (realOf o.toTowerOrigin).Unif := by
  intro hG E _ _ _ _ H D Xo l c Y _ T o II _ _ _ hp _ a
  rw [o.j_eq]
  exact RootFieldNumerics.Un.unif_of (RootFieldNumerics.biholo_of RootFieldNumerics.descend) RootFieldNumerics.locPer RootFieldNumerics.transport RootFieldNumerics.frameVals
    (RootFieldNumerics.perMat_of RootFieldNumerics.perCoord RootFieldNumerics.matStep) (RootFieldNumerics.flagImm_of RootFieldNumerics.rankLem)
    (RootFieldNumerics.countGen_of (RootFieldNumerics.genRigid_of RootFieldNumerics.frameVals)) RootFieldNumerics.potLoc RootFieldNumerics.ptsFam hG (le_add_right hp) (o.refOr a)
    (o.ref_top a) (o.ref_deg a) (o.ample a)
end RootFieldNumerics
