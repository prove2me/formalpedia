-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rig.splitSatPre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:07.887825+00:00
-- url     : https://prove2.me/submissions/5953089f-4b23-4c16-b6a9-68d85debac50

import Mathlib
import Definitions.hex_72.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_SplitSatPre
import Definitions.hex_0d.hex_11.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_SphLocProd
import Definitions.hex_51.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_UnramB
import Definitions.hex_7f.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_SplitSph
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedOfSphericalVectorDictionary
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_23.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfIsCompAlongSplit
import Definitions.hex_65.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRSplit
import Theorems.hex_61.hex_a1.Thm_PositivityTheory_Rg_BcB_F_Rig_eventually_isUnramU
import Theorems.hex_7b.hex_9c.Thm_PositivityTheory_Rg_BcB_F_Rig_hasSatGL_of_isSubquotient
import Theorems.hex_a8.hex_83.Thm_PositivityTheory_Rg_BcB_F_Rig_eventually_sat
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_27.hex_07.Thm_Formalism_IndefR_NX_IsThOf_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c8.hex_64.Thm_Formalism_L2_NC_HC_At_unique
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FactorSeriesSupport_IsPowLabel_unique
import Theorems.hex_2f.hex_b9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_IsLValue_unique
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_IsUpTop_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_fc.hex_cd.Thm_GlobalTheory_PfBCI_split_spherical
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_10.hex_42.Thm_GlobalTheory_SplitSatake_hasSatGL_of_isCompAlong_split
import Theorems.hex_c6.hex_7a.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_unique
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.Rig
theorem _root_.solution : SplitSatPre := by
  intro E _ _ _ n π hπ D D' hD hD'
  filter_upwards [eventually_sat D, eventually_sat D', eventually_isUnramU hπ, hD.compl_mem_cofinite,
    hD'.compl_mem_cofinite] with w h1 h2 hu hw hw' hs
  obtain ⟨S, hS, hSf⟩ := h1
  obtain ⟨S', hS', hS'f⟩ := h2
  have hw2 : ¬ (IsSplitAt w ∧ ¬ D.SplitAt π w) := hw
  have hw2' : ¬ (IsSplitAt w ∧ ¬ D'.SplitAt π w) := hw'
  obtain ⟨P, hPsub, hPc⟩ : D.SplitAt π w := not_not.1 fun h => hw2 ⟨hs, h⟩
  obtain ⟨P', hP'sub, hP'c⟩ : D'.SplitAt π w := not_not.1 fun h => hw2' ⟨hs, h⟩
  have hP := hasSatGL_of_isSubquotient (locProd D.h w (D.σ · w)) (GlobalTheory.SmGL.isSmooth_parInd _ _) P.ρ hPsub
    (GlobalTheory.PfBCI.split_spherical hπ hs P hPc hu) _ hSf
  have hP' := hasSatGL_of_isSubquotient (locProd D'.h w (D'.σ · w)) (GlobalTheory.SmGL.isSmooth_parInd _ _) P'.ρ hP'sub
    (GlobalTheory.PfBCI.split_spherical hπ hs P' hP'c hu) _ hS'f
  have h3 := GlobalTheory.SplitSatake.hasSatGL_of_isCompAlong_split E n π hπ w hs _ _ P.ρ P'.ρ hPc hP'c _ hP
  exact ⟨∑ i, S i, ⟨S, hS, rfl⟩, ⟨S', hS', (h3.unique hP').symm⟩⟩
end PositivityTheory.Rg.BcB.F.Rig
