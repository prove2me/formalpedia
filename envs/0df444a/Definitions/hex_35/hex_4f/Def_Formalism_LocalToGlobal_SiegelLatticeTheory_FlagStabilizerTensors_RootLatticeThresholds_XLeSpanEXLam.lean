-- Prove2me | Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T19:11:02.445153+00:00
-- url     : https://prove2.me/theorems/354fe3d4-7d08-5374-93ad-95776d9b33b7
-- title:
--   XLe Span EXLam
-- statement:
--   Definitions and structural lemmas for XLe Span EXLam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/XLeSpanEXLam.lean

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_07.hex_b0.Thm_Formalism_L2_SG_Closed_TermEqIff_holds
import Theorems.hex_87.hex_d6.Thm_Formalism_L2_SG_Pf_frame_castSucc_sat
import Theorems.hex_b6.hex_1d.Thm_Formalism_L2_SG_Pf_frame_last_sat
import Theorems.hex_05.hex_a5.Thm_Formalism_L2_SG_Pf_mem_NLam_map
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_f1.hex_ef.Thm_P2M_Formalism_L2_SG_Pf_frame_mapL__5c561a98596d
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_6e.hex_49.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_add
import Theorems.hex_1b.hex_02.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_add
import Theorems.hex_7b.hex_6a.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_isom_apply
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
namespace Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Reps
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem lin_isom (s : TT Y u u') : s.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := s.rep.2.2.1
theorem lin_lam (s : TT Y u u') : Formalism.HermitianLatticesTheory.gmap s.lin s.lam' = s.lam := s.rep.2.2.2.1
theorem frame_eq (s : TT Y u u') :
    s.frame = Formalism.L2.SG.Saturated.mapL s.lin (lin_isom s) (lf D (X.Fu u')) := by
  unfold GTerm.frame mapLF
  rw [dif_pos (lin_isom s)]
  rfl
theorem frame_apply (s : TT Y u u') (a : Fin (D.R.rS + 1)) :
    frame s.frame a = s.lin (frame (lf D (X.Fu u')) a) := by
  rw [frame_eq]
  exact congrFun (Formalism.L2.SG.Pf.frame_mapL' s.lin (lin_isom s) (lf D (X.Fu u'))) a
theorem dc_of_toTerm {s s' : TT Y u u'} (h : s.toTerm = s'.toTerm) :
    s.lam = s'.lam ∧ TermDef.DCRel s.lam (lf D (X.Fu u)) s.frame s'.frame := by
  have hl : s.lam = s'.lam := congrArg TermDef.Term.lam h
  refine ⟨hl, ?_⟩
  have hc : HEq s.toTerm.cls s'.toTerm.cls := congr_arg_heq TermDef.Term.cls h
  have hrow : IsRowLat D (X.Fu u) s.lam := (Y.rowsOK u).1 s.lam s.mem
  have key : ∀ (Λ₁ Λ₂ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Λ₁ = Λ₂)
      (x : TermDef.Carrier (TermDef.PD D Λ₁ (lf D (X.Fu u)) u'))
      (y : TermDef.Carrier (TermDef.PD D Λ₂ (lf D (X.Fu u)) u')),
      HEq (TermDef.mk Λ₁ (lf D (X.Fu u)) _ x) (TermDef.mk Λ₂ (lf D (X.Fu u)) _ y) →
        IsRowLat D (X.Fu u) Λ₁ → TermDef.DCRel Λ₁ (lf D (X.Fu u)) x.1 y.1 := by
    intro Λ₁ Λ₂ hΛ x y hxy hr
    subst hΛ
    exact (Formalism.L2.SG.Closed.TermEqIff_holds D u u' (X.Fu u) Λ₁ hr x y).1 (eq_of_heq hxy)
  exact key s.lam s'.lam hl ⟨s.frame, s.rep.2.2.2.2⟩ ⟨s'.frame, s'.rep.2.2.2.2⟩ hc hrow
theorem stabF_of_fix {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (c : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (he : ∀ a, c (F0.e a) = F0.e a) (hz : c F0.z = F0.z) :
    c ∈ stabF D F0 := by
  refine ⟨hc, fun j => ?_, hz⟩
  unfold FlagG.Xa
  rw [Submodule.map_span, Set.image_image]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearEquiv.coe_coe, he]
theorem fix_X {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (c : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (he : ∀ a, c (F0.e a) = F0.e a) : ∀ x ∈ F0.X, c x = x := by
  intro x hx
  unfold FlagG.X at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨a, rfl⟩ := hy; exact he a
  | zero => simp
  | add y w _ _ hy hw => rw [map_add, hy, hw]
  | smul k y _ hy => rw [map_smul, hy]
end Reps
section Fib
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem one_stabF {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) : (1 : (VS D).V ≃ₗ[D.host.E] (VS D).V) ∈ stabF D F0 :=
  stabF_of_fix F0 1 (Formalism.HermitianLatticesTheory.isom (VS D).hT).one_mem (fun _ => rfl) rfl
theorem fib_decomp {s s' : TT Y u u'} (h : s.toTerm = s'.toTerm) :
    s.lam = s'.lam ∧ s.lam' = s'.lam' ∧
    ∃ n ∈ NLam s.lam (lf D (X.Fu u)), ∃ m ∈ NLam s.lam s.frame, s.lin⁻¹ * m * s.lin ∈ NLam s.lam' (lf D (X.Fu u')) ∧
      ∃ c : (VS D).V ≃ₗ[D.host.E] (VS D).V,
      c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ Formalism.HermitianLatticesTheory.gmap c s.lam' = s.lam' ∧
      (∀ a, c ((X.Fu u').e a) = (X.Fu u').e a) ∧ c (X.Fu u').z = (X.Fu u').z ∧
      (∀ a, frame s'.frame a = n (m (frame s.frame a))) ∧ s'.frame.zt = n (m s.frame.zt) ∧
      s'.lin = n * m * s.lin * c := by
  obtain ⟨hl, n, hn, m, hm, hf, hzt⟩ := dc_of_toTerm h
  have hμN : s.lin⁻¹ * m * s.lin ∈ NLam s.lam' (lf D (X.Fu u')) := by
    have := (Formalism.L2.SG.Pf.mem_NLam_map s.lin (lin_isom s) s.lam' (lf D (X.Fu u')) m).1
    rw [lin_lam, ← frame_eq] at this
    exact this hm
  have hC : ∀ a, (s.lin⁻¹ * n⁻¹ * s'.lin) (frame (lf D (X.Fu u')) a) =
      (s.lin⁻¹ * m * s.lin) (frame (lf D (X.Fu u')) a) := by
    intro a
    have h1 : s'.lin (frame (lf D (X.Fu u')) a) = n (m (s.lin (frame (lf D (X.Fu u')) a))) := by
      rw [← frame_apply, ← frame_apply, hf a]
    show s.lin.symm (n.symm (s'.lin _)) = s.lin.symm (m (s.lin _))
    rw [h1, LinearEquiv.symm_apply_apply]
  set μ := s.lin⁻¹ * m * s.lin with hμ
  set c := μ⁻¹ * (s.lin⁻¹ * n⁻¹ * s'.lin) with hcdef
  have hcf : ∀ a, c (frame (lf D (X.Fu u')) a) = frame (lf D (X.Fu u')) a := by
    intro a
    show μ.symm ((s.lin⁻¹ * n⁻¹ * s'.lin) _) = _
    rw [hC a]
    exact μ.symm_apply_apply _
  have he : ∀ a, c ((X.Fu u').e a) = (X.Fu u').e a := by
    intro a
    have := hcf (Fin.castSucc a)
    rwa [Formalism.L2.SG.Pf.frame_castSucc_sat] at this
  have hz : c (X.Fu u').z = (X.Fu u').z := by
    have := hcf (Fin.last _)
    rwa [Formalism.L2.SG.Pf.frame_last_sat] at this
  have hiso : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := by
    refine (Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem hμN.1.1) ?_
    exact (Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem ((Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem
      ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem (lin_isom s)) ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem hn.1.1)) (lin_isom s')
  have hg : Formalism.HermitianLatticesTheory.gmap c s'.lam' = s.lam' := by
    rw [hcdef, Formalism.L2.SG.Pf.gmap_mul, Formalism.L2.SG.Pf.gmap_mul, Formalism.L2.SG.Pf.gmap_mul, lin_lam, ← hl,
      Formalism.L2.SG.Pf.gmap_inv hn.1.2, Formalism.L2.SG.Pf.gmap_inv (lin_lam s), Formalism.L2.SG.Pf.gmap_inv hμN.1.2]
  have hl' : s.lam' = s'.lam' := by
    have hrow : IsRowLat D (X.Fu u') s.lam' := (Y.rowsOK u').1 _ s.mem'
    exact ((Y.rowsOK u').2 s.lam' hrow).unique ⟨s.mem', 1, one_stabF _, Formalism.L2.SG.Pf.gmap_one _⟩
      ⟨s'.mem', c, stabF_of_fix _ c hiso he hz, hg⟩
  refine ⟨hl, hl', n, hn, m, hm, hμN, c, hiso, by rw [← hl'] at hg; exact hg, he, hz, hf, hzt, ?_⟩
  rw [hcdef, hμ]
  group
def cPerp {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (c : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hX : ∀ x ∈ F0.X, c x = x) :
    perpS (VS D) F0.X →ₗ[D.host.E] perpS (VS D) F0.X :=
  ((c : (VS D).V →ₗ[D.host.E] (VS D).V).comp (perpS (VS D) F0.X).subtype).codRestrict (perpS (VS D) F0.X)
    (fun x => by
      intro y hy
      show (VS D).hT y (c x.1) = 0
      rw [← hX y hy, Formalism.L2.SG.Saturated.isom_apply hc]
      exact x.2 y hy)
def indW {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (c : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hX : ∀ x ∈ F0.X, c x = x) : WbQ D F0 →ₗ[D.host.E] WbQ D F0 :=
  Submodule.mapQ (F0.X.comap (perpS (VS D) F0.X).subtype) (F0.X.comap (perpS (VS D) F0.X).subtype)
    (cPerp F0 c hc hX) (fun x hx => by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
      show c x.1 ∈ F0.X
      rw [hX _ hx]; exact hx)
theorem indW_mk {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (c : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hX : ∀ x ∈ F0.X, c x = x) (x : perpS (VS D) F0.X) :
    indW F0 c hc hX (Submodule.Quotient.mk x) = Submodule.Quotient.mk (cPerp F0 c hc hX x) :=
  Submodule.mapQ_apply _ _ _ _
theorem indW_mem {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (c : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (he : ∀ a, c (F0.e a) = F0.e a) (hz : c F0.z = F0.z)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Formalism.HermitianLatticesTheory.gmap c Λ = Λ) :
    ⇑(indW F0 c hc (fix_X F0 c he)) ∈ autLz D F0 Λ := by
  refine ⟨c, stabF_of_fix F0 c hc he hz, hΛ, fun x hx => ?_⟩
  rw [indW_mk]
  rfl
variable (Y) in
theorem fib_data (t : RT Y u u') (s₀ s : fib Y t) : ∃ c : (VS D).V ≃ₗ[D.host.E] (VS D).V,
    c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ Formalism.HermitianLatticesTheory.gmap c s₀.1.lam' = s₀.1.lam' ∧
      (∀ a, c ((X.Fu u').e a) = (X.Fu u').e a) ∧ c (X.Fu u').z = (X.Fu u').z ∧
      s.1.lam = s₀.1.lam ∧ s.1.lam' = s₀.1.lam' ∧
      ∃ n ∈ NLam s₀.1.lam (lf D (X.Fu u)), ∃ μ ∈ NLam s₀.1.lam' (lf D (X.Fu u')),
        s.1.lin = n * s₀.1.lin * μ * c := by
  obtain ⟨hl, hl', n, hn, m, -, hμ, c, hc, hg, he, hz, -, -, hs⟩ := fib_decomp (s₀.2.trans s.2.symm)
  refine ⟨c, hc, hg, he, hz, hl.symm, hl'.symm, n, hn, _, hμ, ?_⟩
  rw [hs]
  group
variable (Y) in

def cOf (t : RT Y u u') (s₀ s : fib Y t) : (VS D).V ≃ₗ[D.host.E] (VS D).V := Classical.choose (fib_data Y t s₀ s)
theorem cOf_spec (t : RT Y u u') (s₀ s : fib Y t) :
    cOf Y t s₀ s ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ Formalism.HermitianLatticesTheory.gmap (cOf Y t s₀ s) s₀.1.lam' = s₀.1.lam' ∧
      (∀ a, cOf Y t s₀ s ((X.Fu u').e a) = (X.Fu u').e a) ∧ cOf Y t s₀ s (X.Fu u').z = (X.Fu u').z ∧
      s.1.lam = s₀.1.lam ∧ s.1.lam' = s₀.1.lam' ∧
      ∃ n ∈ NLam s₀.1.lam (lf D (X.Fu u)), ∃ μ ∈ NLam s₀.1.lam' (lf D (X.Fu u')),
        s.1.lin = n * s₀.1.lin * μ * cOf Y t s₀ s :=
  Classical.choose_spec (fib_data Y t s₀ s)
variable (Y) in

def phi (t : RT Y u u') (s₀ : fib Y t) (s : fib Y t) : autLz D (X.Fu u') s₀.1.lam' :=
  ⟨⇑(indW (X.Fu u') (cOf Y t s₀ s) (cOf_spec t s₀ s).1 (fix_X _ _ (cOf_spec t s₀ s).2.2.1)),
    indW_mem _ _ _ (cOf_spec t s₀ s).2.2.1 (cOf_spec t s₀ s).2.2.2.1 _ (cOf_spec t s₀ s).2.1⟩
end Fib
section Move
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
end Move
def IotaKer : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (s₁ s₂ t₁ t₂ : TT Y u u')
    (n₁ n₂ m₁ m₂ c₁ c₂ : (VS D).V ≃ₗ[D.host.E] (VS D).V),
    s₂.lam = s₁.lam → t₁.lam = s₁.lam → t₂.lam = s₁.lam →
    s₂.lam' = s₁.lam' → t₁.lam' = s₁.lam' → t₂.lam' = s₁.lam' →
    n₁ ∈ NLam s₁.lam (lf D (X.Fu u)) → n₂ ∈ NLam s₁.lam (lf D (X.Fu u)) →
    m₁ ∈ NLam s₁.lam s₁.frame → m₂ ∈ NLam s₁.lam s₂.frame →
    c₁ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT → c₂ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT →
    Formalism.HermitianLatticesTheory.gmap c₁ s₁.lam' = s₁.lam' → Formalism.HermitianLatticesTheory.gmap c₂ s₁.lam' = s₁.lam' →
    (∀ a, c₁ ((X.Fu u').e a) = (X.Fu u').e a) → (∀ a, c₂ ((X.Fu u').e a) = (X.Fu u').e a) →
    c₁ (X.Fu u').z = (X.Fu u').z → c₂ (X.Fu u').z = (X.Fu u').z →
    t₁.lin = n₁ * m₁ * s₁.lin * c₁ → t₂.lin = n₂ * m₂ * s₂.lin * c₂ →
    iotaOf Y.TR (Y.cs u) (Y.cs u') s₁ = iotaOf Y.TR (Y.cs u) (Y.cs u') s₂ →
    iotaOf Y.TR (Y.cs u) (Y.cs u') t₁ = iotaOf Y.TR (Y.cs u) (Y.cs u') t₂ →
    ∀ x ∈ orth (VS D) (X.Fu u').X, (c₂ * c₁⁻¹) x - x ∈ (X.Fu u').X
section Pair
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
def TrivW (U : Submodule D.host.E (VS D).V) (φ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : Prop :=
  (∀ x ∈ U, φ x ∈ U) ∧ ∀ x ∈ orth (VS D) U, φ x - x ∈ U
end Pair
end Formalism.L2.SG.Pf.FinXP


