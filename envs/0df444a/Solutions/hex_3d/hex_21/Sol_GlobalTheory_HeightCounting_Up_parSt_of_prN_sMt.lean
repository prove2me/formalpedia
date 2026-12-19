-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Up.parSt_of_prN_sMt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:36:27.287999+00:00
-- url     : https://prove2.me/submissions/46599765-01a9-4737-9a75-e7730056813b

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_1a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodRowCuspParamStatement
import Definitions.hex_5f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParameterLawsEmptyStatement
import Definitions.hex_9d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllOfInputsStatement
import Definitions.hex_7f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowLocalAllStatement
import Definitions.hex_dc.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySizesCongruencesHostFactsColumnChoicesStatement
import Definitions.hex_d0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeOfPublishedStatement
import Definitions.hex_35.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParameterStatementAll
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_01.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_gen
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_22.hex_0f.Thm_Formalism_MainNotions_DIV_Ev_and
import Theorems.hex_db.hex_b2.Thm_Formalism_MainNotions_DIV_Ev_of_all
import Theorems.hex_3a.hex_6b.Thm_Formalism_MainNotions_FamU_and
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_05.hex_3d.Thm_GlobalTheory_BlockComplement_AE_and
import Theorems.hex_7f.hex_b4.Thm_GlobalTheory_Core_Rk_TrueD_bare
import Theorems.hex_f8.hex_ce.Thm_GlobalTheory_EX_SzRow_and
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_8b.hex_bf.Thm_GlobalTheory_Fc_EvP_and
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_Fc_ParEv_and
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_Fc_RowE_and
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_00.hex_83.Thm_GlobalTheory_Fc_Row_and
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_02.hex_30.Thm_GlobalTheory_Mem_Top_Bl_StepW_and
import Theorems.hex_96.hex_2d.Thm_GlobalTheory_Mem_Top_Bl_StepW_of_all
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_37.hex_f6.Thm_GlobalTheory_Mem_Top_Ev_and
import Theorems.hex_3f.hex_53.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_and
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_of_all
import Theorems.hex_1e.hex_ad.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_of_evLgG
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_04.hex_4c.Thm_GlobalTheory_RepsObj_row
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_8a.hex_f8.Thm_GlobalTheory_SphLabelOps_SameDC_trans
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_6f.hex_b1.Thm_GlobalTheory_T_base_change_of_hypotheses
import Theorems.hex_47.hex_eb.Thm_GlobalTheory_T_eventually_sizes_congruences_hostFacts_columnChoices
import Theorems.hex_da.hex_9b.Thm_GlobalTheory_T_good_row_cusp_param
import Theorems.hex_25.hex_2f.Thm_GlobalTheory_T_lift_all_of_inputs
import Theorems.hex_9a.hex_3b.Thm_GlobalTheory_T_parameter_laws_empty
import Theorems.hex_58.hex_8d.Thm_GlobalTheory_T_row_local_all
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_f2.hex_16.Thm_P2M_GlobalTheory_Mem_Top_large__and_8c3820c4d570
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
namespace GlobalTheory.HeightCounting.Up
theorem _root_.solution : PrN → SMt → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, ParSt hL := by
  intro hN hM hL
  have hlift := GlobalTheory.T.lift_all_of_inputs hN hL
  have hloc := GlobalTheory.T.row_local_all hN hL
  have hsz := GlobalTheory.T.eventually_sizes_congruences_hostFacts_columnChoices
  refine Step.trans (Step.and (Step.and (Step.and (Step.of_evLgG (KP := KPx) (p := fun _ _ _ _ => True) hlift)
    (Step.of_evLgG hloc)) (Step.of_evLgG hsz)) hM) (Step.of_all ?_)
  rintro K B f T - hKP - ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ w hS P x l
  obtain ⟨cp⟩ := hS.1
  obtain ⟨⟨M, ad, mt⟩⟩ := h4 w hS P x
  have hpar : ParIn hL (Dof x) (cfOf x) (repOf x.r.Y) l.a.A.row := ParIn.ofSt l.a
  have hLift := h1 hKP w cp x.o.Z _ _ x.m.z x.s.p0 x.r.Y x.m.intersectionNumber_baseChange x.m.exAt x.m.inGeo x.fits.grp x.fits.grpAt l.a.A.row hpar
    M _ _ ad mt
  have hLoc := h2 hKP w cp x.o.Z _ _ x.m.z x.s.p0 x.r.Y x.m.intersectionNumber_baseChange x.m.exAt x.m.inGeo x.fits.grp x.fits.grpAt l.a.A.row hpar
  obtain ⟨-, -, -, hEFK, hCM, hDef, -⟩ := h3 hKP T w x.o.Z
  have hLaws := GlobalTheory.T.parameter_laws_empty hN hL (Dof x) (cfOf x) (repOf x.r.Y) l.a.A.row l.a.A.bare hpar
  have hconds := GlobalTheory.T.base_change_of_hypotheses hN.bc hN.what₂.bern hN.ds hN.gen hN.std hL (Dof x) l.a.A.wdT l.a.A.au l.a.cg l.a.au
  exact GlobalTheory.T.good_row_cusp_param (Dof x) l.a.A.row hLaws hconds hEFK hCM hDef hLift hLoc
end GlobalTheory.HeightCounting.Up
