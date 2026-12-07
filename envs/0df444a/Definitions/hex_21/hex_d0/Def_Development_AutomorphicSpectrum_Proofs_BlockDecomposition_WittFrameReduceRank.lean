-- Prove2me | Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:25:55.8229+00:00
-- url     : https://prove2.me/theorems/21d022f6-3f4b-5bd7-99ae-d03cc98b20b3
-- title:
--   Witt Frame Reduce Rank
-- statement:
--   Definitions and structural lemmas for Witt Frame Reduce Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_7b.hex_53.Thm_PositivityTheory_ThKEst_Sieg_yx_eq_one
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
namespace GlobalTheory.CompanionTheory.RedCov.Levi
section Ring
variable {R : Type} [CommRing R] {n m : ℕ}
structure Fr (s : R →+* R) (J : Matrix (Fin n) (Fin n) R) (J' : Matrix (Fin m) (Fin m) R)
    (P : Matrix (Fin n) (Fin m) R) (Q : Matrix (Fin m) (Fin n) R) (x y : Matrix (Fin n) (Fin 1) R) : Prop where
  ss : ∀ a, s (s a) = a
  herm : cT s J = J
  gram : cT s P * J * P = J'
  QP : Q * P = 1
  Qx : Q * x = 0
  Qy : Q * y = 0
  res : P * Q + x * (cT s y * J) + y * (cT s x * J) = 1
  xx : cT s x * J * x = 0
  yy : cT s y * J * y = 0
  xy : cT s x * J * y = 1
  xP : cT s x * J * P = 0
  yP : cT s y * J * P = 0
variable {s : R →+* R} {J : Matrix (Fin n) (Fin n) R} {J' : Matrix (Fin m) (Fin m) R}
  {P : Matrix (Fin n) (Fin m) R} {Q : Matrix (Fin m) (Fin n) R} {x y : Matrix (Fin n) (Fin 1) R}
theorem Fr.cc (h : Fr s J J' P Q x y) {a b : Type} (M : Matrix a b R) : cT s (cT s M) = M :=
  Matrix.ext fun _ _ => h.ss _
theorem cT_zero (s : R →+* R) {a b : Type} : cT s (0 : Matrix a b R) = 0 :=
  Matrix.ext fun _ _ => by simp [cT]
theorem Fr.adj (h : Fr s J J' P Q x y) {a b : ℕ} {U : Matrix (Fin n) (Fin a) R} {V : Matrix (Fin n) (Fin b) R}
    (e : cT s U * J * V = 0) : cT s V * J * U = 0 := by
  have := congrArg (cT s) e
  rwa [Formalism.UG.cT_mul, Formalism.UG.cT_mul, h.cc, h.herm, cT_zero, ← Matrix.mul_assoc] at this
theorem Fr.Px (h : Fr s J J' P Q x y) : cT s P * J * x = 0 := h.adj h.xP
theorem Fr.Py (h : Fr s J J' P Q x y) : cT s P * J * y = 0 := h.adj h.yP
theorem Fr.ext_right (h : Fr s J J' P Q x y) {k : Type} {M N : Matrix k (Fin n) R} (e1 : M * P = N * P)
    (e2 : M * x = N * x) (e3 : M * y = N * y) : M = N := by
  have key : ∀ L : Matrix k (Fin n) R, L = L * P * Q + L * x * (cT s y * J) + L * y * (cT s x * J) := fun L => by
    conv_lhs => rw [← Matrix.mul_one L, ← h.res]
    simp only [Matrix.mul_add, Matrix.mul_assoc]
  rw [key M, key N, e1, e2, e3]
theorem Fr.gramQ (h : Fr s J J' P Q x y) : J' * Q = cT s P * J := by
  have e : cT s P * J * (P * Q + x * (cT s y * J) + y * (cT s x * J)) = cT s P * J := by rw [h.res, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc _ x, ← Matrix.mul_assoc _ y, h.Px, h.Py, ← Matrix.mul_assoc _ P, h.gram] at e
  simpa using e
theorem Fr.herm' (h : Fr s J J' P Q x y) : cT s J' = J' := by
  rw [← h.gram, Formalism.UG.cT_mul, Formalism.UG.cT_mul, h.cc, h.herm, Matrix.mul_assoc]
theorem Fr.Qgram (h : Fr s J J' P Q x y) : cT s Q * J' = J * P := by
  have := congrArg (cT s) h.gramQ
  rwa [Formalism.UG.cT_mul, Formalism.UG.cT_mul, h.herm', h.cc, h.herm] at this
def iM (P : Matrix (Fin n) (Fin m) R) (Q : Matrix (Fin m) (Fin n) R) (g : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin n) (Fin n) R := 1 - P * Q + P * g * Q
theorem Fr.iM_P (h : Fr s J J' P Q x y) (g : Matrix (Fin m) (Fin m) R) : iM P Q g * P = P * g := by
  simp [iM, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, h.QP]
theorem Fr.levi_embedding_fixes_vector (h : Fr s J J' P Q x y) (g : Matrix (Fin m) (Fin m) R) : iM P Q g * x = x := by
  simp [iM, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, h.Qx]
theorem Fr.iM_y (h : Fr s J J' P Q x y) (g : Matrix (Fin m) (Fin m) R) : iM P Q g * y = y := by
  simp [iM, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, h.Qy]
theorem iM_one (P : Matrix (Fin n) (Fin m) R) (Q : Matrix (Fin m) (Fin n) R) : iM P Q 1 = 1 := by simp [iM]
theorem Fr.iM_mul (h : Fr s J J' P Q x y) (g g' : Matrix (Fin m) (Fin m) R) :
    iM P Q g * iM P Q g' = iM P Q (g * g') := by
  refine h.ext_right ?_ ?_ ?_
  · rw [Matrix.mul_assoc, h.iM_P, ← Matrix.mul_assoc, h.iM_P, h.iM_P, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, h.levi_embedding_fixes_vector, h.levi_embedding_fixes_vector, h.levi_embedding_fixes_vector]
  · rw [Matrix.mul_assoc, h.iM_y, h.iM_y, h.iM_y]
theorem Fr.xJ_iM (h : Fr s J J' P Q x y) (g : Matrix (Fin m) (Fin m) R) : cT s x * J * iM P Q g = cT s x * J := by
  simp only [iM, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, h.xP]
  simp
theorem Fr.yJ_iM (h : Fr s J J' P Q x y) (g : Matrix (Fin m) (Fin m) R) : cT s y * J * iM P Q g = cT s y * J := by
  simp only [iM, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, h.yP]
  simp
theorem Fr.PJ_iM (h : Fr s J J' P Q x y) (g : Matrix (Fin m) (Fin m) R) :
    cT s P * J * iM P Q g = J' * g * Q := by
  simp only [iM, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, h.gram, Matrix.mul_one]
  rw [h.gramQ]
  simp
theorem Fr.iM_unitary (h : Fr s J J' P Q x y) {g : Matrix (Fin m) (Fin m) R} (hg : cT s g * J' * g = J') :
    cT s (iM P Q g) * J * iM P Q g = J := by
  have hx : cT s (iM P Q g) * J * x = J * x := by
    have := congrArg (cT s) (h.xJ_iM g)
    rw [Formalism.UG.cT_mul, Formalism.UG.cT_mul, h.cc, h.herm] at this
    rw [Matrix.mul_assoc]; exact this
  have hy : cT s (iM P Q g) * J * y = J * y := by
    have := congrArg (cT s) (h.yJ_iM g)
    rw [Formalism.UG.cT_mul, Formalism.UG.cT_mul, h.cc, h.herm] at this
    rw [Matrix.mul_assoc]; exact this
  have hP : cT s (iM P Q g) * J * P = cT s Q * (cT s g * J') := by
    have := congrArg (cT s) (h.PJ_iM g)
    rw [Formalism.UG.cT_mul, Formalism.UG.cT_mul, h.cc, h.herm, Formalism.UG.cT_mul, Formalism.UG.cT_mul, h.herm'] at this
    rw [Matrix.mul_assoc]; exact this
  refine h.ext_right ?_ ?_ ?_
  · rw [Matrix.mul_assoc, h.iM_P, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ J' g, hg,
      h.Qgram]
  · rw [Matrix.mul_assoc, h.levi_embedding_fixes_vector, hx]
  · rw [Matrix.mul_assoc, h.iM_y, hy]
def Fr.iU (h : Fr s J J' P Q x y) : UJ s J' →* UJ s J where
  toFun g := ⟨⟨iM P Q g.1.1, iM P Q (g.1⁻¹).1, by rw [h.iM_mul, Units.mul_inv, iM_one], by
    rw [h.iM_mul, Units.inv_mul, iM_one]⟩, h.iM_unitary g.2⟩
  map_one' := Subtype.ext (Units.ext (iM_one P Q))
  map_mul' g g' := Subtype.ext (Units.ext (by
    change iM P Q (g.1.1 * g'.1.1) = iM P Q g.1.1 * iM P Q g'.1.1
    rw [h.iM_mul]))
section Line
variable {M M' : Matrix (Fin n) (Fin n) R} {β β' : R}
end Line
section Cols
variable {r : ℕ}
abbrev hd {k : Type} (X : Matrix k (Fin (r + 1)) R) : Matrix k (Fin 1) R := X.submatrix id fun _ => 0
abbrev tl {k : Type} (X : Matrix k (Fin (r + 1)) R) : Matrix k (Fin r) R := X.submatrix id Fin.succ
def blk (d : R) (c : Matrix (Fin 1) (Fin r) R) (B : Matrix (Fin r) (Fin r) R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i j => Fin.cases (Fin.cases d (fun j => c 0 j) j) (fun i => Fin.cases 0 (fun j => B i j) j) i
end Cols
end Ring
section Fld
open GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {K : Type} [Field K] {n m : ℕ}
variable {s : K →+* K} {J : Matrix (Fin n) (Fin n) K} {J' : Matrix (Fin m) (Fin m) K}
  {P : Matrix (Fin n) (Fin m) K} {Q : Matrix (Fin m) (Fin n) K} {x y : Matrix (Fin n) (Fin 1) K}
end Fld
section Witt
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin m) (Fin m) E} {P : Matrix (Fin n) (Fin m) E}
  {Q : Matrix (Fin m) (Fin n) E} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
variable (h : Fr (σ : E →+* E) J J' P Q (hd X) (hd Y)) (hW : IsWittFrame σ J X Y)
include h hW
end Witt
section Adelic
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open scoped TensorProduct
theorem Fr.map {R R' : Type} [CommRing R] [CommRing R'] {n m : ℕ} {s : R →+* R} {s' : R' →+* R'} (φ : R →+* R')
    (hs : ∀ a, φ (s a) = s' (φ a)) (ss' : ∀ a, s' (s' a) = a) {J : Matrix (Fin n) (Fin n) R}
    {J' : Matrix (Fin m) (Fin m) R} {P : Matrix (Fin n) (Fin m) R} {Q : Matrix (Fin m) (Fin n) R}
    {x y : Matrix (Fin n) (Fin 1) R} (h : Fr s J J' P Q x y) :
    Fr s' (J.map φ) (J'.map φ) (P.map φ) (Q.map φ) (x.map φ) (y.map φ) := by
  have c : ∀ {a b : Type} (M : Matrix a b R), cT s' (M.map φ) = (cT s M).map φ :=
    fun M => Matrix.ext fun i j => (hs _).symm
  refine ⟨ss', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c, h.herm]
  · rw [c, ← Matrix.map_mul, ← Matrix.map_mul, h.gram]
  · rw [← Matrix.map_mul, h.QP, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, h.Qx, Matrix.map_zero _ (map_zero _)]
  · rw [← Matrix.map_mul, h.Qy, Matrix.map_zero _ (map_zero _)]
  · rw [c, c, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (map_add φ), ← Matrix.map_add _ (map_add φ), h.res, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [c, ← Matrix.map_mul, ← Matrix.map_mul, h.xx, Matrix.map_zero _ (map_zero _)]
  · rw [c, ← Matrix.map_mul, ← Matrix.map_mul, h.yy, Matrix.map_zero _ (map_zero _)]
  · rw [c, ← Matrix.map_mul, ← Matrix.map_mul, h.xy, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [c, ← Matrix.map_mul, ← Matrix.map_mul, h.xP, Matrix.map_zero _ (map_zero _)]
  · rw [c, ← Matrix.map_mul, ← Matrix.map_mul, h.yP, Matrix.map_zero _ (map_zero _)]
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin m) (Fin m) E} {P : Matrix (Fin n) (Fin m) E}
  {Q : Matrix (Fin m) (Fin n) E} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
theorem Fr.ad (hσ : IsCMExt F E σ) (h : Fr (σ : E →+* E) J J' P Q (hd X) (hd Y)) :
    Fr (sigR (AF F) σ) (JR (AF F) J) (JR (AF F) J') (adMat F P) (adMat F Q) (adMat F (hd X)) (adMat F (hd Y)) :=
  h.map (inclR (AF F)) (fun a => (sigRA_inclR a).symm) (sigRA_sigRA σ hσ)
def Fr.iG (h : Fr (sigR (AF F) σ) (JR (AF F) J) (JR (AF F) J') (adMat F P) (adMat F Q) (adMat F (hd X)) (adMat F (hd Y))) :
    GAd σ J' →* GAd σ J := h.iU
variable (h : Fr (sigR (AF F) σ) (JR (AF F) J) (JR (AF F) J') (adMat F P) (adMat F Q) (adMat F (hd X)) (adMat F (hd Y)))
end Adelic
section Adelic2
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' yx_eq_one)
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin m) (Fin m) E} {P : Matrix (Fin n) (Fin m) E}
  {Q : Matrix (Fin m) (Fin n) E} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
variable (h : Fr (sigR (AF F) σ) (JR (F := F) (AF F) J) (JR (AF F) J') (adMat F P) (adMat F Q) (adMat F (hd X)) (adMat F (hd Y)))
variable (F E) in

def dd {k : ℕ} (t : Fin k → ℝ) : Fin k → AF F ⊗[F] E := fun i => algebraMap (AF F) (AF F ⊗[F] E) (rId F (t i)) - 1
variable (σ J) in

def tM {k : ℕ} (U V : Matrix (Fin n) (Fin k) E) (t : Fin k → ℝ) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E) :=
  1 + adMat F U * diagonal (dd F E t) * (cT (sigR (AF F) σ) (adMat F V) * JR (F := F) (AF F) J) +
    adMat F V * diagonal (dd F E (-t)) * (cT (sigR (AF F) σ) (adMat F U) * JR (F := F) (AF F) J)
end Adelic2
section Adelic3
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero')
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin m) (Fin m) E} {P : Matrix (Fin n) (Fin m) E}
  {Q : Matrix (Fin m) (Fin n) E} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
variable (F E) in

def d1 (c : ℝ) : AF F ⊗[F] E := algebraMap (AF F) (AF F ⊗[F] E) (rId F c) - 1
variable (h : Fr (sigR (AF F) σ) (JR (AF F) J) (JR (AF F) J') (adMat F P) (adMat F Q) (adMat F (hd X)) (adMat F (hd Y)))
end Adelic3
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
end GlobalTheory.CompanionTheory.RedCov.Levi
end


