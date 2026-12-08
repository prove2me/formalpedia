-- Prove2me | Definitions.hex_f0.hex_05.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PositionOneOfUnique
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PositionOneOfUnique
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T06:49:56.708054+00:00
-- url     : https://prove2.me/theorems/f0058dd3-5d23-548b-ab51-0bcf0b3aa248
-- title:
--   Position One Of Unique
-- statement:
--   Definitions and structural lemmas for Position One Of Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/PositionOneOfUnique.lean

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_77.hex_f3.Thm_GlobalTheory_LocFrame_colN_eq_mulVec
import Theorems.hex_f8.hex_b4.Thm_GlobalTheory_LocFrame_commute_locGL_locGL
import Theorems.hex_56.hex_db.Thm_GlobalTheory_LocFrame_comp_mulVec
import Theorems.hex_b2.hex_2a.Thm_GlobalTheory_LocFrame_conj_val
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_LocFrame_exists_isBesFrame
import Theorems.hex_75.hex_3c.Thm_GlobalTheory_LocFrame_exists_isFJFrameT
import Theorems.hex_a4.hex_82.Thm_GlobalTheory_LocFrame_fourierJacobiVectors_source
import Theorems.hex_af.hex_09.Thm_GlobalTheory_LocFrame_map_piW_locGL
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_34.hex_66.Thm_GlobalTheory_RootEx_Radical_conj_val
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
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
section Chain
section Step
variable {V V₀ W W₀ : HSp D} {ρ : ℕ}
def xZeroQ (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ ρ) : Matrix (Fin W.rank) (Fin V.rank) D.host.E := dW.e * dV.qX
def xLastQ (dV : HypDec V V₀ (ρ + 1)) (dW : HypDec W W₀ ρ) (z' : Fin W₀.rank → D.host.E) :
    Matrix (Fin W.rank) (Fin V.rank) D.host.E :=
  (Matrix.of fun y (i : Fin (ρ + 1)) => besselAuxiliaryVectors dW z' i y) * dV.qX
theorem mul_qX_colN {m : ℕ} (d : HypDec V V₀ ρ) (M : Matrix (Fin m) (Fin ρ) D.host.E) (i : ℕ) :
    (M * d.qX) *ᵥ colN d.e i = colN M i := by
  by_cases hi : i < ρ
  · rw [colN_eq_mulVec _ hi, colN_eq_mulVec _ hi, mulVec_mulVec, Matrix.mul_assoc, qX_e, Matrix.mul_one]
  · rw [colN, colN, dif_neg hi, dif_neg hi, mulVec_zero]
variable {n n' : Type} {c c' : ℕ}
def IsFrameCompatibleAtPlace (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) (x : Matrix (Fin W.rank) (Fin V.rank) D.host.E)
    (β' : LatFrame (Fv D.host.F v) (n' ⊕ Fin c') (Fin V.rank)) (β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin W.rank)) : Prop :=
  ∀ (h' : 0 < c') (h : 0 < c), vec β (.inr ⟨0, h⟩) = x.map τ *ᵥ vec β' (.inr ⟨0, h'⟩)
end Step
structure ChainDec (Y X : ℕ → HSp D) (s : ℕ) where

  V₀ : ℕ → HSp D

  L : ℕ → HSp D

  ζ : ∀ i, Fin (L i).rank → D.host.E

  dE : ∀ i ρ, i + ρ = s → HypDec (Y (2 * i)) (V₀ i) ρ

  oE : ∀ i, i ≤ s → OrthDec (V₀ i) (X (2 * i)) (L i)

  dO : ∀ i ρ, i + ρ = s → HypDec (Y (2 * i + 1)) (X (2 * i + 1)) ρ

  line : ∀ i, i ≤ s → IsLineVec (L i) (ζ i)
variable {Y X : ℕ → HSp D} {s : ℕ} (C : ChainDec Y X s)
def ChainDec.z₀ (i ρ : ℕ) (h : i + ρ = s) : Fin (C.V₀ i).rank → D.host.E := vecB (C.oE i (Nat.le.intro h)) (C.ζ i)
def ChainDec.z (i ρ : ℕ) (h : i + ρ = s) : Fin (Y (2 * i)).rank → D.host.E := (C.dE i ρ h).i₀ *ᵥ C.z₀ i ρ h
variable (ψ : AddChar (AF D.host.F) ℂ) (hψ : ∀ x, ‖ψ x‖ = 1) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
  {n : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (γ : ∀ j, LatFrame (Fv D.host.F v) (n j) (Fin (X j).rank))
structure IsRule (β : ∀ j c, j + c = 2 * s + 1 → LatFrame (Fv D.host.F v) (n j ⊕ Fin c) (Fin (Y j).rank)) : Prop where

  even : ∀ i ρ (h : i + ρ = s), IsBesFrame ψ (C.dE i ρ h) (C.oE i (Nat.le.intro h)) (C.ζ i) (weilChar ψ hψ τ) τ
    (β (2 * i) (2 * ρ + 1) (by omega)) (γ (2 * i))

  odd : ∀ i ρ (h : i + ρ = s), IsFJFrameT ψ (C.dO i ρ h) (C.ζ i) (weilChar ψ hψ τ) τ
    (β (2 * i + 1) (2 * ρ) (by omega)) (γ (2 * i + 1))

  start : vec (β (2 * 0) (2 * s + 1) (by omega)) (.inr ⟨s, by omega⟩) = τ ∘ C.z 0 s (Nat.zero_add s)

  stepOdd : ∀ i ρ (h : i + ρ = s), IsFrameCompatibleAtPlace τ (xZeroQ (C.dE i ρ h) (C.dO i ρ h))
    (β (2 * i) (2 * ρ + 1) (by omega)) (β (2 * i + 1) (2 * ρ) (by omega))

  stepEven : ∀ i σ (h : i + (σ + 1) = s),
    IsFrameCompatibleAtPlace τ (xLastQ (srcDec (C.dO i (σ + 1) h)) (C.dE (i + 1) σ (by omega)) (C.z₀ (i + 1) σ (by omega)))
      (β (2 * i + 1) (2 * (σ + 1)) (by omega)) (β (2 * (i + 1)) (2 * σ + 1) (by omega))
theorem normScale_coef {θ : Fv D.host.F v} (p : ℕ) (a : D.host.E) (t₀ : Fv D.host.F v) {i : ℕ} (hi : i < p) :
    normScale θ (fun i => τ (coef p a i)) t₀ i = t₀ / θ ^ i := by
  rw [normScale, Finset.prod_congr rfl (g := fun _ => θ⁻¹) fun l hl => by
    rw [coef, if_pos (by have := Finset.mem_range.1 hl; omega), map_one, one_div], Finset.prod_const, Finset.card_range,
    inv_pow, div_eq_mul_inv]
theorem xZeroQ_first {V V₀ W W₀ : HSp D} {ρ : ℕ} (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ ρ) (z) (h : 0 < ρ)
    (t : Fv D.host.F v) : (xZeroQ dV dW).map τ *ᵥ (t • (τ ∘ besselAuxiliaryVectors dV z 0)) = t • (τ ∘ fourierJacobiVectors dW 0) := by
  rw [mulVec_smul, ← comp_mulVec, besselAuxiliaryVectors, fourierJacobiVectors, if_pos h, if_pos h, xZeroQ, mul_qX_colN]
theorem xLastQ_first {V V₀ W W₀ : HSp D} {σ : ℕ} (dV : HypDec V V₀ (σ + 1)) (dW : HypDec W W₀ σ) (z) (t : Fv D.host.F v) :
    (xLastQ (srcDec dV) dW z).map τ *ᵥ ((t * τ D.host.xi0) • (τ ∘ fourierJacobiVectors dV 0)) = t • (τ ∘ besselAuxiliaryVectors dW z 0) := by
  have h : τ D.host.xi0 • (τ ∘ fourierJacobiVectors dV 0) = τ ∘ fourierJacobiVectors (srcDec dV) 0 := by
    rw [fourierJacobiVectors_source, if_pos σ.succ_pos]
    exact funext fun y => (map_mul τ _ _).symm
  rw [mul_smul, h, mulVec_smul, ← comp_mulVec, fourierJacobiVectors, if_pos σ.succ_pos, xLastQ, mul_qX_colN, colN, dif_pos σ.succ_pos]
  rfl
theorem exists_isRule : ∃ β, IsRule C ψ hψ τ γ β := by
  have hx : τ D.host.xi0 ≠ 0 := (map_ne_zero τ).2 cmHost_imaginaryGenerator_ne_zero
  choose βE hE hE' using fun i ρ (h : i + ρ = s) => exists_isBesFrame hψ (C.dE i ρ h) (C.oE i (Nat.le.intro h))
    (C.line i (Nat.le.intro h)) τ hx (γ (2 * i)) (pow_ne_zero ρ hx)
  choose βO hO hO' using fun i ρ (h : i + ρ = s) => exists_isFJFrameT hψ (C.dO i ρ h)
    (C.line i (Nat.le.intro h)) τ hx (γ (2 * i + 1)) (pow_ne_zero ρ hx)
  have glue (j c : ℕ) (h : j + c = 2 * s + 1) : ∃ b : LatFrame (Fv D.host.F v) (n j ⊕ Fin c) (Fin (Y j).rank),
      (∀ i ρ h', j = 2 * i → HEq b (βE i ρ h')) ∧ ∀ i ρ h', j = 2 * i + 1 → HEq b (βO i ρ h') := by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · obtain ⟨ρ, rfl⟩ : ∃ ρ, c = 2 * ρ + 1 := ⟨s - i, by omega⟩
      refine ⟨βE i ρ (by omega), fun i' ρ' h' e => ?_, fun i' ρ' h' e => by omega⟩
      obtain rfl : i = i' := by omega
      obtain rfl : ρ = ρ' := by omega
      rfl
    · obtain ⟨ρ, rfl⟩ : ∃ ρ, c = 2 * ρ := ⟨s - i, by omega⟩
      refine ⟨βO i ρ (by omega), fun i' ρ' h' e => by omega, fun i' ρ' h' e => ?_⟩
      obtain rfl : i = i' := by omega
      obtain rfl : ρ = ρ' := by omega
      rfl
  choose β h1 h2 using glue
  have e1 (i ρ h h') : β (2 * i) (2 * ρ + 1) h = βE i ρ h' := eq_of_heq (h1 _ _ h i ρ h' rfl)
  have e2 (i ρ h h') : β (2 * i + 1) (2 * ρ) h = βO i ρ h' := eq_of_heq (h2 _ _ h i ρ h' rfl)
  refine ⟨β, fun i ρ h => e1 i ρ _ h ▸ hE i ρ h, fun i ρ h => e2 i ρ _ h ▸ hO i ρ h, ?_, fun i ρ h _ h0 => ?_,
    fun i σ h _ _ => ?_⟩
  · rw [e1 0 s _ (Nat.zero_add s), (hE' 0 s _).2, normScale_coef τ _ _ _ s.lt_succ_self, div_self (pow_ne_zero _ hx),
      one_smul, besselAuxiliaryVectors, if_neg (lt_irrefl _), if_pos rfl]
    rfl
  · rw [e1 i ρ _ h, e2 i ρ _ h, (hE' i ρ h).2, (hO' i ρ h).2, normScale_coef τ _ _ _ ρ.succ_pos,
      normScale_coef τ _ _ _ (show 0 < ρ by omega), xZeroQ_first τ _ _ _ (by omega)]
  · rw [e1 (i + 1) σ _ (by omega), e2 i _ _ h, (hE' _ _ _).2, (hO' _ _ h).2, normScale_coef τ _ _ _ σ.succ_pos,
      normScale_coef τ _ _ _ σ.succ_pos, pow_zero, div_one, div_one, pow_succ, xLastQ_first]
    rfl
variable {C ψ hψ τ γ} {β : ∀ j c, j + c = 2 * s + 1 → LatFrame (Fv D.host.F v) (n j ⊕ Fin c) (Fin (Y j).rank)}
end Chain
section Periods
open GlobalTheory.RootEx (N colE rowE IsNEquiv)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (schT schM)
variable (V : HSp D) {S : Finset (HeightOneSpectrum (𝓞 D.host.F))} (τ : ∀ v : S, D.host.E →ₐ[D.host.F] Fv D.host.F v)
def locGLs {ι : Type} [Fintype ι] [DecidableEq ι] (β : ∀ v : S, LatFrame (Fv D.host.F v) ι (Fin V.rank)) :
    (∀ v : S, GL ι (Fv D.host.F v)) →* GA D V :=
  MonoidHom.noncommPiCoprod (fun v : S => locGL V (τ v) (β v)) fun _ _ h x y =>
    commute_locGL_locGL V _ _ (fun e => h (Subtype.ext e)) _ _ x y
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ} (β : ∀ v : S, LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank))
  (ν : ∀ v : S, Measure (Fv D.host.F v))
def posAt (p q : S → ℕ) (l : (GA D V → ℂ) → ℂ) : (GA D V → ℂ) → ℂ :=
  exList ν (fun v => locReg V (τ v) (β v)) p q (Finset.univ : Finset S).toList l
def pos1 (l : (GA D V → ℂ) → ℂ) : (GA D V → ℂ) → ℂ := posAt V τ β ν (fun _ => c / 2 + 1) (fun _ => 1) l
variable {V} {U : Submodule ℂ (GA D V → ℂ)} (hU : IsFinStable V U)
section Bes
variable (ψ : AddChar (AF D.host.F) ℂ) {V₀ A L : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (o : OrthDec V₀ A L)
  (ζ : Fin L.rank → D.host.E) (μ : Measure (GA D A)) (𝓕 : Set (GA D A)) (νN : Measure (flagN d)) (𝓝 : Set (flagN d))
def besPos (q : S → ℕ) (φ : GA D A → ℂ) : (GA D V → ℂ) → ℂ :=
  posAt V τ β ν (fun _ => ρ + 1) q (besPer ψ 1 d o ζ μ 𝓕 νN 𝓝 φ)
def besPos1 (φ : GA D A → ℂ) : (GA D V → ℂ) → ℂ := besPos τ β ν ψ d o ζ μ 𝓕 νN 𝓝 (fun _ => 1) φ
end Bes
section FJ
variable (V) in

def IsSchAt (ψw : AddChar (Fv D.host.F v) Circle) (τw : D.host.E →ₐ[D.host.F] Fv D.host.F v)
    (b : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank)) (ρ : ℕ) {Z : Type} (J : GA D V → (Z → ℂ) → Z → ℂ)
    (T : SB (n → Fv D.host.F v) →ₗ[ℂ] Z → ℂ) : Prop :=
  (∀ (β₀ : n → Fv D.host.F v) (Φ₀ Φ₁ : SB (n → Fv D.host.F v)), Φ₁.1 = schT β₀ Φ₀.1 →
    T Φ₁ = J (locGL V τw b (colE c (ρ + 1) β₀)) (T Φ₀)) ∧
  ∀ (u : n → Fv D.host.F v) (Φ₀ Φ₁ : SB (n → Fv D.host.F v)), Φ₁.1 = schM ψw u Φ₀.1 →
    T Φ₁ = J (locGL V τw b (rowE c ρ u)) (T Φ₀)
variable (ψv : ∀ v : S, AddChar (Fv D.host.F v) Circle)
open Classical in

def IsSchModel (ρ : ℕ) {Z : Type} (J : GA D V → (Z → ℂ) → Z → ℂ)
    (T : MultilinearMap ℂ (fun v : S => SB (n → Fv D.host.F v)) (Z → ℂ)) : Prop :=
  ∀ Φ (v : S), IsSchAt V (ψv v) (τ v) (β v) ρ J (T.toLinearMap Φ v)
def fjInt (ρ : ℕ) (b : (GA D V → ℂ) → ℂ) (F : GA D V → ℂ) (Φ : ∀ v : S, SB (n → Fv D.host.F v))
    (x : ∀ v : S, n → Fv D.host.F v) : ℂ :=
  (∏ v, (Φ v).1 (x v)) * b (rTrans (locGLs V τ β fun v => colE c (ρ + 1) (x v)) F)
variable (U) in

def IsFJBase (ρ : ℕ) (fj : (GA D V → ℂ) → (∀ v : S, SB (n → Fv D.host.F v)) → ℂ) (b : (GA D V → ℂ) → ℂ) : Prop :=
  (∀ v : S, ∀ g ∈ N _ n c (ρ + 1), ∀ F ∈ U,
    b (rTrans (locGL V (τ v) (β v) g) F) = (ψv v (GlobalTheory.RootEx.simpleSum g) : ℂ) * b F) ∧
  ∀ F ∈ U, ∀ Φ, Integrable (fjInt τ β ρ b F Φ) (Measure.pi fun v => Measure.pi fun _ => ν v) ∧
    fj F Φ = ∫ x, fjInt τ β ρ b F Φ x ∂(Measure.pi fun v => Measure.pi fun _ => ν v)
variable (U) in

def IsFJPos (ρ : ℕ) (q : S → ℕ) (fj : (GA D V → ℂ) → (∀ v : S, SB (n → Fv D.host.F v)) → ℂ) (b' : (GA D V → ℂ) → ℂ) :
    Prop :=
  ∃ b, IsFJBase τ β ν U ψv ρ fj b ∧ ∀ F ∈ U, b' F = posAt V τ β ν (fun _ => ρ + 1) q b F
variable (U) in

def IsPos1 (ρ : ℕ) (fj : (GA D V → ℂ) → (∀ v : S, SB (n → Fv D.host.F v)) → ℂ) (b₁ : (GA D V → ℂ) → ℂ) : Prop :=
  IsFJPos τ β ν U ψv ρ (fun _ => 1) fj b₁
variable (ψ : AddChar (AF D.host.F) ℂ) {V₀ L : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (ζ : Fin L.rank → D.host.E)
def jacLineT : GA D V → (WO L V₀ → ℂ) → WO L V₀ → ℂ := jacT ψ d L (yZero L ρ ζ)
def jacLineS (x : GA D V) (f : WO V₀ L → ℂ) : WO V₀ L → ℂ := star (jacS ψ d L (zEll L ρ ζ) x (star f))
variable (μ : Measure (GA D V₀)) (𝓕 : Set (GA D V₀)) (νN : Measure (flagN d)) (𝓝 : Set (flagN d))
variable (U) in

def IsFJPosT (omz : Om L V₀) (T : MultilinearMap ℂ (fun v : S => SB (n → Fv D.host.F v)) (WO L V₀ → ℂ)) (q : S → ℕ)
    (φ : GA D V₀ → ℂ) (b' : (GA D V → ℂ) → ℂ) : Prop :=
  IsFJPos τ β ν U ψv ρ q (fun F Φ => fjPer ψ d ζ omz μ 𝓕 νN 𝓝 φ F (T Φ)) b'
variable (U) in

def IsFJPosS (omz : Om V₀ L) (T : MultilinearMap ℂ (fun v : S => SB (n → Fv D.host.F v)) (WO V₀ L → ℂ)) (q : S → ℕ)
    (φ : GA D V₀ → ℂ) (b' : (GA D V → ℂ) → ℂ) : Prop :=
  IsFJPos τ β ν U ψv ρ q (fun F Φ => fjSrc ψ d ζ omz μ 𝓕 νN 𝓝 φ F (star (T Φ))) b'
end FJ
end Periods
section Examples
def hypDecZero (S : HSp D) : HypDec S S 0 where
  e := 0
  e' := 0
  i₀ := 1
  ee := Subsingleton.elim _ _
  e'e' := Subsingleton.elim _ _
  e'e := Subsingleton.elim _ _
  iso := by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  i₀e := Matrix.mul_zero _
  i₀e' := Matrix.mul_zero _
  rank_add := rfl
def orthDecZero (S : HSp D) : OrthDec S (diagSp D 0 ![] 0 0) S where
  iA := 0
  iB := 1
  isoA := Matrix.ext fun i => i.elim0
  isoB := by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  orth := Matrix.mul_zero _
  rank_add := Nat.zero_add _
def exY (D : D7) : ℕ → HSp D
  | 0 | 1 => diagSp D 3 ![false, false, true] 2 1
  | 2 => diagSp D 2 ![false, true] 1 1
  | _ => diagSp D 1 ![false] 1 0
def exX (D : D7) : ℕ → HSp D
  | 0 => diagSp D 0 ![] 0 0
  | 2 => diagSp D 1 ![true] 0 1
  | _ => diagSp D 1 ![false] 1 0
def exChain (D : D7) : ChainDec (exY D) (exX D) 1 where
  V₀ i := match i with
    | 0 => diagSp D 1 ![false] 1 0
    | _ => diagSp D 2 ![false, true] 1 1
  L _ := diagSp D 1 ![false] 1 0
  ζ _ _ := 1
  dE i ρ h := match i, ρ, h with
    | 0, 1, _ => hypDecThree D
    | 1, 0, _ => hypDecZero _
    | 1, _ + 1, h => absurd h (by omega)
    | _ + 2, _, h => absurd h (by omega)
  oE i h := match i, h with
    | 0, _ => orthDecZero _
    | 1, _ => (orthDecPlane D).symm
  dO i ρ h := match i, ρ, h with
    | 0, 1, _ => hypDecThree D
    | 1, 0, _ => hypDecZero _
    | 1, _ + 1, h => absurd h (by omega)
    | _ + 2, _, h => absurd h (by omega)
  line _ _ := ⟨rfl, by
    rw [diagSp_gram]
    change ∑ i : Fin 1, star (1 : D.host.E) * ∑ j : Fin 1, Matrix.diagonal (fun i => Examples₂.sgn (![false] i)) i j * 1 ≠ 0
    simp [Examples₂.sgn]⟩
example (ψ : AddChar (AF D.host.F) ℂ) (hψ : ∀ x, ‖ψ x‖ = 1) :
    ∃ (v : HeightOneSpectrum (𝓞 D.host.F)) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v),
      ∃ β, IsRule (n := fun j => Fin (exX D j).rank) (exChain D) ψ hψ τ (fun _ => LatFrame.refl _ _) β := by
  obtain ⟨v, ⟨τ⟩⟩ := GlobalTheory.AdelicU.exists_split_place (isCMExt_host D)
  exact ⟨v, τ, exists_isRule _ _ _ _ _⟩
example (a : D.host.E) : (List.range 4).map (coef 3 (-a)) = [1, 1, -a, -1] := by simp [coef, List.range_succ]
example (a : D.host.E) : (List.range 3).map (normScale 1 (coef 2 (-a)) 1) = [1, 1, -a] := by
  simp [normScale, coef, List.range_succ, Finset.prod_range_succ]
example (V : HSp D) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) (g : GL (Fin V.rank) (Fv D.host.F v)) :
    (mt V (locGL V τ (LatFrame.refl _ _) g)).map (piW τ) = g.val := by
  rw [map_piW_locGL, conj_val]
  change (1 : Matrix _ _ _) * g.val * (1 : Matrix _ _ _) = _
  rw [Matrix.one_mul, Matrix.mul_one]
example (V : HSp D) {n : Type} [Fintype n] [DecidableEq n] {c : ℕ} (U : Submodule ℂ (GA D V → ℂ)) (ρ : ℕ) (τ β ν ψv)
    (b : (GA D V → ℂ) → ℂ) : IsFJBase (S := ∅) (n := n) (c := c) τ β ν U ψv ρ (fun F _ => b F) b := by
  refine ⟨fun v => isEmptyElim v, fun F _ Φ => ?_⟩
  have h : fjInt τ β ρ b F Φ = fun _ => b F := funext fun x => by
    rw [fjInt, Finset.prod_of_isEmpty, one_mul, Subsingleton.elim (fun v => GlobalTheory.RootEx.colE c (ρ + 1) (x v)) 1, map_one]
    exact congrArg b (funext fun y => congrArg F (mul_one y))
  rw [h, Measure.pi_of_empty]
  exact ⟨integrable_const _, by simp⟩
end Examples
end GlobalTheory.LocFrame
end


