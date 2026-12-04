-- Prove2me | Definitions.hex_79.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameIota
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameIota
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:41:12.342686+00:00
-- url     : https://prove2.me/theorems/79e4fb25-c5c2-54d0-91c0-ea3c56a05bd9
-- title:
--   Scalar Frame Iota
-- statement:
--   Definitions and structural lemmas for Scalar Frame Iota, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFrameIota.lean

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameIotaA
import Definitions.hex_83.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfM
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_36.hex_b9.Thm_Formalism_L2_SG_Pf_ScalarFrameIota_glob_beta
import Theorems.hex_d8.hex_40.Thm_Formalism_L2_SG_Pf_ScalarFrameIota_proj_exists
import Theorems.hex_ca.hex_c5.Thm_Formalism_L2_SG_Pf_ScalarFramePf_Xs_frameAct_inv
import Theorems.hex_f1.hex_ca.Thm_Formalism_L2_SG_Pf_ScalarFramePf_Xsp_eq_Xs
import Theorems.hex_bd.hex_d5.Thm_Formalism_L2_SG_Pf_ScalarFramePf_baseChangeAt_sum
import Theorems.hex_ea.hex_32.Thm_Formalism_L2_SG_Pf_ScalarFramePf_bcP_mem_X
import Theorems.hex_d4.hex_aa.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_bc
import Theorems.hex_97.hex_de.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_iso
import Theorems.hex_66.hex_99.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_lat
import Theorems.hex_b0.hex_83.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_mem_X
import Theorems.hex_51.hex_e5.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_symm_lat
import Theorems.hex_df.hex_a0.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_symm_mem_X
import Theorems.hex_a6.hex_c6.Thm_Formalism_L2_SG_Pf_ScalarFramePf_gfacts_of
import Theorems.hex_db.hex_1b.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_bcP
import Theorems.hex_04.hex_42.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_sub_left
import Theorems.hex_c5.hex_1d.Thm_Formalism_L2_SG_Pf_ScalarFramePf_hermitian_base_change_smul
import Theorems.hex_21.hex_5f.Thm_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF
import Theorems.hex_09.hex_a1.Thm_Formalism_L2_SG_Pf_ScalarFramePf_iso_span
import Theorems.hex_0a.hex_28.Thm_Formalism_L2_SG_Pf_mem_gSmul
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_3c.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_h_sub_left
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_28.hex_8a.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF__4e26e0138dd4
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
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
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
namespace Formalism.L2.SG.Pf.ScalarFrameIota
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
  Formalism.L2.SG.Pf.ScalarFramePf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Local
variable {D : D7} (Z : LocDat D) (p : PlF D)
theorem mem_perpP {X : Submodule (D.s.atP p).Ep (Vp D p)} {v : Vp D p} :
    v ∈ (locH Z p).perp X ↔ ∀ x ∈ X, (locH Z p).h v x = 0 := Iff.rfl
def XO (X : Submodule (D.s.atP p).Ep (Vp D p)) : Submodule (Z.M p).L.O (Vp D p) where
  carrier := (X : Set (Vp D p))
  add_mem' hx hy := X.add_mem hx hy
  zero_mem' := X.zero_mem
  smul_mem' c x hx := by rw [Subring.smul_def]; exact X.smul_mem _ hx
theorem h_bc (x y : (VS D).V) :
    (locH Z p).h (baseChange₂ D p x) (baseChange₂ D p y) = (D.s.atP p).ιE ((VS D).hT y x) := by
  have h := hermitian_base_change_smul (Z := Z) (p := p) 1 x y
  rw [one_smul, one_mul] at h
  rw [h]
  rfl
theorem betaL_proj {r : ℕ} (e u : Fin r → (VS D).V) (v : Vp D p) :
    betaL p (LinearMap.id - ∑ a, ((VS D).hT (e a)).smulRight (u a)) v =
      v - ∑ a, (locH Z p).h v (baseChange₂ D p (e a)) • baseChange₂ D p (u a) := by
  let φ : Vp D p →ₗ[(D.s.atP p).Ep] Vp D p :=
    { toFun := fun v => v - ∑ a, (locH Z p).h v (baseChange₂ D p (e a)) • baseChange₂ D p (u a)
      map_add' := fun v w => by
        simp only [(locH Z p).h_add_left, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c v => by
        simp only [(locH Z p).h_smul_left, mul_smul, ← Finset.smul_sum, smul_sub, RingHom.id_apply] }
  have hφ : betaL p (LinearMap.id - ∑ a, ((VS D).hT (e a)).smulRight (u a)) = φ := by
    refine (Pi.basisFun (D.s.atP p).Ep (Fin (nV D))).ext fun i => ?_
    rw [betaL_basis]
    show _ = Pi.basisFun (D.s.atP p).Ep (Fin (nV D)) i -
      ∑ a, (locH Z p).h (Pi.basisFun (D.s.atP p).Ep (Fin (nV D)) i) (baseChange₂ D p (e a)) • baseChange₂ D p (u a)
    rw [Pi.basisFun_apply, ← baseChangeAt_frame]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, map_sub]
    rw [baseChangeAt_sum (p := p) Finset.univ]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h_bc]
  exact LinearMap.congr_fun hφ v
theorem loc_gen (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hL : Submodule.IsLattice D.host.E Λ)
    (hU : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ) {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T')
    (X₁ : Submodule (D.s.atP p).Ep (Vp D p)) (hX : ∀ a, baseChange₂ D p (F'.fl.e a) ∈ X₁) {x : Vp D p}
    (hx : x ∈ lattice₂ D Z.M p Λ) (hxo : x ∈ (locH Z p).perp X₁) :
    x ∈ Submodule.span (Z.M p).L.O (baseChange₂ D p '' (Lrep Λ F' : Set (VS D).V)) := by
  obtain ⟨u, hu⟩ := proj_exists Λ hL hU F'
  have hPv : ∀ v, (LinearMap.id - ∑ a, ((VS D).hT (F'.fl.e a)).smulRight (u a) :
      (VS D).V →ₗ[D.host.E] (VS D).V) v = v - ∑ a, (VS D).hT (F'.fl.e a) v • u a := fun v => by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply]
  have h1 : betaL p (LinearMap.id - ∑ a, ((VS D).hT (F'.fl.e a)).smulRight (u a)) x = x := by
    have h0 : ∀ a ∈ Finset.univ, (locH Z p).h x (baseChange₂ D p (F'.fl.e a)) • baseChange₂ D p (u a) = 0 := fun a _ => by
      rw [(mem_perpP Z p).1 hxo _ (hX a), zero_smul]
    rw [betaL_proj, Finset.sum_eq_zero h0, sub_zero]
  have h2 : ∀ y ∈ lattice₂ D Z.M p Λ, betaL p (LinearMap.id - ∑ a, ((VS D).hT (F'.fl.e a)).smulRight (u a)) y ∈
      Submodule.span (Z.M p).L.O (baseChange₂ D p '' (Lrep Λ F' : Set (VS D).V)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      rw [betaL_bc]
      exact Submodule.subset_span ⟨_, by rw [hPv]; exact hu v hv, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y y' _ _ hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
    | smul o y _ hy =>
      rw [Subring.smul_def, map_smul, ← Subring.smul_def]
      exact Submodule.smul_mem _ _ hy
  rw [← h1]
  exact h2 x hx
theorem g_loc (Λ : Submodule (𝓞 D.host.E) (VS D).V) (gg : Loc.SplitG (Z.M p).L)
    (hgg : (Z.M p).split = some gg) {l : (VS D).V} (hl : l ∈ Λ) :
    baseChange₂ D p (((gS D : ℕ) : 𝓞 D.host.E) • l) ∈
      (locH Z p).smulLat (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (gg.q : (D.s.atP p).Fp))
        (lattice₂ D Z.M p Λ) := by
  obtain ⟨-, -, -, -, -, hm⟩ := Z.agree p
  rw [hgg] at hm
  rcases hs : (D.s.atP p).split with _ | sg
  · rw [hs] at hm
    simp at hm
  · rw [hs] at hm
    obtain ⟨-, hq⟩ := hm
    have hres : Loc.resChar p ∈ ({D.host.g 0, D.host.g 1} : Finset ℕ) := (D.s_split p).1 (by rw [hs]; rfl)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, gS D = Loc.resChar p * k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hres
      rcases hres with h | h
      · exact ⟨D.host.g 1, by rw [h]; rfl⟩
      · exact ⟨D.host.g 0, by rw [h, mul_comm]; rfl⟩
    have e : baseChange₂ D p (((gS D : ℕ) : 𝓞 D.host.E) • l) = (k : (Z.M p).L.O) •
        (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (gg.q : (D.s.atP p).Fp) • baseChange₂ D p l) := by
      rw [Subring.smul_def, hq, sg.q_eq, map_natCast, Subring.coe_natCast, smul_smul, ← Nat.cast_mul,
        mul_comm, ← hk, Nat.cast_smul_eq_nsmul (𝓞 D.host.E), Nat.cast_smul_eq_nsmul (D.s.atP p).Ep,
        map_nsmul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨baseChange₂ D p l, Submodule.subset_span ⟨l, hl, rfl⟩, rfl⟩)
theorem bcP_N (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T : D.host.E} (F : LFlag (VS D) D.R.rS T)
    (gg : Loc.SplitG (Z.M p).L) (hgg : (Z.M p).split = some gg) {v : (VS D).V}
    (hv : v ∈ Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ ⊔ XLam Λ F) :
    baseChange₂ D p v ∈ (locH Z p).smulLat (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (gg.q : (D.s.atP p).Fp))
        (lattice₂ D Z.M p Λ) ⊔
      (lattice₂ D Z.M p Λ ⊓ XO Z p ((locH Z p).X (fun a => sF Z p a • baseChange₂ D p (frame F a)))) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  refine Submodule.add_mem_sup ?_ ⟨Submodule.subset_span ⟨z, hz.1, rfl⟩, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (Formalism.L2.SG.Pf.mem_gSmul (gS D) Λ y).1 hy
    exact g_loc Z p Λ gg hgg hw
  · have h := hz.2
    rw [Xsp_eq_Xs] at h
    exact bcP_mem_X Z p (frame F) (sF Z p) (isUnit_sF Z p) h
theorem loc_beta (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T)
    (F' : LFlag (VS D) D.R.rS T') (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (gg : Loc.SplitG (Z.M p).L) (hgg : (Z.M p).split = some gg)
    (hglob : ∀ w ∈ Lrep Λ F', β w - w ∈ Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ ⊔ XLam Λ F)
    {x : Vp D p} (hx : x ∈ Submodule.span (Z.M p).L.O (baseChange₂ D p '' (Lrep Λ F' : Set (VS D).V))) :
    betaP p β x - x ∈ (locH Z p).smulLat (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (gg.q : (D.s.atP p).Fp))
        (lattice₂ D Z.M p Λ) ⊔
      (lattice₂ D Z.M p Λ ⊓ XO Z p ((locH Z p).X (fun a => sF Z p a • baseChange₂ D p (frame F a)))) := by
  have key : ∀ w ∈ Lrep Λ F', betaP p β (baseChange₂ D p w) - baseChange₂ D p w ∈
      (locH Z p).smulLat (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (gg.q : (D.s.atP p).Fp)) (lattice₂ D Z.M p Λ) ⊔
        (lattice₂ D Z.M p Λ ⊓ XO Z p ((locH Z p).X (fun a => sF Z p a • baseChange₂ D p (frame F a)))) := by
    intro w hw
    rw [betaP_bc, ← map_sub]
    exact bcP_N Z p Λ F gg hgg (hglob w hw)
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    exact key w hw
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, add_sub_add_comm]
    exact add_mem ha hb
  | smul c a _ ha =>
    have e : betaP p β (c • a) - c • a = c • (betaP p β a - a) := by
      simp only [Subring.smul_def, map_smul, smul_sub]
    rw [e]
    exact Submodule.smul_mem _ c ha
theorem iotaG_main (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E}
    (F : LFlag (VS D) D.R.rS T) (F' F'' : LFlag (VS D) D.R.rS T') (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hF : FixedHyp D Λ F) (hc' : IsFixedConv Λ (gS D) F') (hc'' : IsFixedConv Λ (gS D) F'')
    (ha' : IsAdmissible Λ (gS D) F F') (ha'' : IsAdmissible Λ (gS D) F F'')
    (hP : IsPair Λ F F' F'' β (gS D))
    (hG : GFacts Λ (frame F) (frameAct (frame F') (admXi D Λ F F')⁻¹)
      (frameAct (frame F'') (admXi D Λ F F'')⁻¹) β)
    (gg : Loc.SplitG (Z.M p).L) (hgg : (Z.M p).split = some gg) :
    IotaG (locH Z p) (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (gg.q : (D.s.atP p).Fp)) (lattice₂ D Z.M p Λ)
      (fun a => sF Z p a • baseChange₂ D p (frame F a))
      (fun b => sF' Z p b • baseChange₂ D p (frameAct (frame F') (admXi D Λ F F')⁻¹ b))
      (fun b => sF' Z p b • baseChange₂ D p (frameAct (frame F'') (admXi D Λ F F'')⁻¹ b)) (betaP p β) := by
  have hglob := glob_beta Λ F F' F'' β hF hc' hc'' ha' ha'' hP
  have hX1 : ∀ a, baseChange₂ D p (F'.fl.e a) ∈
      (locH Z p).X (fun b => sF' Z p b • baseChange₂ D p (frameAct (frame F') (admXi D Λ F F')⁻¹ b)) := by
    intro a
    refine bcP_mem_X Z p _ (sF' Z p) (isUnit_sF' Z p) ?_
    have h := Xs_frameAct_inv (S := VS D) (frame F') (admXi D Λ F F') (admissibility_witness_unitriangular Λ F F').1
      (admissibility_witness_unitriangular Λ F F').2
    have h2 : F'.fl.e a ∈ Xsp F' := Submodule.subset_span ⟨a, rfl⟩
    rw [Xsp_eq_Xs, ← h] at h2
    exact h2
  have hL1 : ∀ x' ∈ lattice₂ D Z.M p Λ, x' ∈ (locH Z p).perp
      ((locH Z p).X (fun b => sF' Z p b • baseChange₂ D p (frameAct (frame F') (admXi D Λ F F')⁻¹ b))) →
      betaP p β x' - x' ∈
        (locH Z p).smulLat (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (gg.q : (D.s.atP p).Fp))
          (lattice₂ D Z.M p Λ) ⊔
        (lattice₂ D Z.M p Λ ⊓ XO Z p ((locH Z p).X (fun a => sF Z p a • baseChange₂ D p (frame F a)))) :=
    fun x' hx hxo => loc_beta Z p Λ F F' β gg hgg hglob (loc_gen Z p Λ hF.1 hF.2.1 F' _ hX1 hx hxo)
  have hX0 : ∀ a ∈ (locH Z p).X (fun a => sF Z p a • baseChange₂ D p (frame F a)),
      ∀ b ∈ (locH Z p).X (fun a => sF Z p a • baseChange₂ D p (frame F a)), (locH Z p).h a b = 0 := by
    apply iso_span
    intro i j
    rw [h_bcP, brS, hG.fiso j i, map_zero, mul_zero]
  have hiso : ∀ v w, (locH Z p).h (betaP p β v) (betaP p β w) = (locH Z p).h v w := betaP_iso Z p β hG.iso
  constructor
  · intro x x' hx hx' hxo hx'o hd
    obtain ⟨n, hn, a, ha, hna⟩ := Submodule.mem_sup.1 (hL1 x' hx' hx'o)
    refine ⟨x + a, betaP p β x', Submodule.add_mem _ hx ha.1, betaP_lat Z p β Λ hG.lam hx', ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_perpP]
      intro b hb
      rw [(locH Z p).h_add_left, (mem_perpP Z p).1 hxo b hb, hX0 a ha.2 b hb, add_zero]
    · rw [mem_perpP]
      intro b hb
      have hb1 := betaP_symm_mem_X Z p β _ _ (sF' Z p) (isUnit_sF' Z p) hG.xmap' hb
      rw [← LinearEquiv.apply_symm_apply (betaP p β) b, hiso]
      exact (mem_perpP Z p).1 hx'o _ hb1
    · rw [show x - (x + a) = -a by abel]
      exact Submodule.neg_mem _ ha.2
    · rw [sub_self]
      exact Submodule.zero_mem _
    · have e : x + a - betaP p β x' = (x - x') - n := by
        rw [← sub_add_cancel (betaP p β x') x', ← hna]
        abel
      rw [e]
      exact Submodule.sub_mem _ hd hn
  · intro x x'' hx hx'' hxo hx''o hd
    obtain ⟨y, rfl⟩ := (betaP p β).surjective x''
    rw [LinearEquiv.symm_apply_apply]
    have hy : y ∈ lattice₂ D Z.M p Λ := by
      have h := betaP_symm_lat Z p β Λ hG.lam' hx''
      rwa [LinearEquiv.symm_apply_apply] at h
    have hyo : y ∈ (locH Z p).perp
        ((locH Z p).X (fun b => sF' Z p b • baseChange₂ D p (frameAct (frame F') (admXi D Λ F F')⁻¹ b))) := by
      rw [mem_perpP]
      intro b hb
      rw [← hiso]
      exact (mem_perpP Z p).1 hx''o _ (betaP_mem_X Z p β _ _ (sF' Z p) (isUnit_sF' Z p) hG.xmap hb)
    obtain ⟨n, hn, a, ha, hna⟩ := Submodule.mem_sup.1 (hL1 y hy hyo)
    refine ⟨x - a, y, Submodule.sub_mem _ hx ha.1, hy, ?_, hyo, ?_, ?_, ?_⟩
    · rw [mem_perpP]
      intro b hb
      rw [ScalarFramePf.h_sub_left, (mem_perpP Z p).1 hxo b hb, hX0 a ha.2 b hb, sub_zero]
    · rw [sub_sub_cancel]
      exact ha.2
    · rw [sub_self]
      exact Submodule.zero_mem _
    · have e : x - a - y = (x - betaP p β y) + n := by
        rw [← sub_add_cancel (betaP p β y) y, ← hna]
        abel
      rw [e]
      exact Submodule.add_mem _ hd hn
end Local
end Formalism.L2.SG.Pf.ScalarFrameIota
namespace Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
  Formalism.L2.SG.Pf.ScalarFramePf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem iotaStep_holds : ScalarFramePf.IotaStep := by
  intro D Z Λ T T' F F' F'' β hF hl' hl'' hc' hc'' ha' ha'' hP hg' hg'' hs hsc hG' hG'' hT hT' p gg hgg
  exact ScalarFrameIota.iotaG_main Z p Λ F F' F'' β hF hc' hc'' ha' ha'' hP
    (gfacts_of Λ F F' F'' β hF hl' hl'' hc' hc'' hP hs hsc hG' hG'' hT hT') gg hgg
end Formalism.L2.SG.Pf


