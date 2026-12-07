-- Prove2me | solution 2 for GlobalTheory.UnipMean.coord_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:46:56.653789+00:00
-- url     : https://prove2.me/submissions/fc83c14e-6c1d-4b47-92e6-8278b2642242

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalMeanEqVolumeMulRationalMean
import Theorems.hex_e4.hex_54.Thm_GlobalTheory_UnipMean_exists_right_inv
import Theorems.hex_65.hex_e4.Thm_GlobalTheory_UnipMean_unit_aux
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_93.hex_30.Thm_Formalism_LogVandermondeBounds_StandardLattice_half_add_half
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_AutFunCompare_adj_adj
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_bb.hex_d6.Thm_GlobalTheory_CartanTrace_adj_mul
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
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
import Theorems.hex_87.hex_e6.Thm_GlobalTheory_MixModel_half_add_half
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7}
open GlobalTheory.MixModel (rat gA giA half ofMat)
set_option maxHeartbeats 4000000
namespace GlobalTheory.UnipMean
theorem _root_.solution (V V' : HSp D) {r s : ℕ} (C C' : Matrix (Fin V.rank) (Fin r) D.host.E)
    (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E) (hs : IsIsoSplit V V' C B) (h1 : adj D C * V.gram * C' = 1)
    (h3 : adj D C' * V.gram * B = 0) (m : Matrix (Fin s) (Fin r) D.host.E) (hm : m.rank = s)
    (X : Mx D s V'.rank) : ∃ n : NI V C, coord V (m * adj D C' * V.gram) B n = X := by
  obtain ⟨m', hm'⟩ := exists_right_inv m hm
  have hr : ∀ {a b : ℕ} (P : Matrix (Fin V.rank) (Fin a) D.host.E) (Q : Matrix (Fin V.rank) (Fin b) D.host.E),
      rat (adj D P * V.gram * Q) = GlobalTheory.MixModel.adj (rat P) ⬝ (gA V ⬝ rat Q) := by
    intro a b P Q
    rw [GlobalTheory.MixModel.rat_mul, GlobalTheory.MixModel.rat_mul, Matrix.mul_assoc]
    rfl
  set c := rat C with hc
  set b := rat B with hb
  set c' := rat C' with hc'
  set G := gA V with hG
  set G' := gA V' with hG'
  have f1 : GlobalTheory.MixModel.adj c ⬝ (G ⬝ c) = 0 := by
    rw [← hr, show adj D C * V.gram * C = 0 from hs.frame.2.2, GlobalTheory.MixModel.rat_zero]
  have f2 : GlobalTheory.MixModel.adj c ⬝ (G ⬝ b) = 0 := by rw [← hr, hs.orth, GlobalTheory.MixModel.rat_zero]
  have f3 : GlobalTheory.MixModel.adj b ⬝ (G ⬝ b) = G' := by rw [← hr, hs.isom]; rfl
  have f6 : GlobalTheory.MixModel.adj c' ⬝ (G ⬝ b) = 0 := by rw [← hr, h3, GlobalTheory.MixModel.rat_zero]
  have f4 : GlobalTheory.MixModel.adj b ⬝ (G ⬝ c) = 0 := by
    have := congrArg GlobalTheory.MixModel.adj f2
    rwa [GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_adj, GlobalTheory.MixModel.adj_gA,
      GlobalTheory.MixModel.adj_zero, Matrix.mul_assoc] at this
  have f5 : GlobalTheory.MixModel.adj c' ⬝ (G ⬝ c) = 1 := by
    have := congrArg GlobalTheory.MixModel.adj (show GlobalTheory.MixModel.adj c ⬝ (G ⬝ c') = 1 by
      rw [← hr, h1, GlobalTheory.MixModel.rat_one])
    rwa [GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_adj, GlobalTheory.MixModel.adj_gA,
      GlobalTheory.MixModel.adj_one, Matrix.mul_assoc] at this
  have e1 : ∀ {q : ℕ} (Y : Matrix (Fin r) (Fin q) (AE D)), GlobalTheory.MixModel.adj c ⬝ (G ⬝ (c ⬝ Y)) = 0 := fun Y => by
    rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc, f1, Matrix.zero_mul]
  have e2 : ∀ {q : ℕ} (Y : Matrix (Fin V'.rank) (Fin q) (AE D)), GlobalTheory.MixModel.adj c ⬝ (G ⬝ (b ⬝ Y)) = 0 := fun Y => by
    rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc, f2, Matrix.zero_mul]
  have e3 : ∀ {q : ℕ} (Y : Matrix (Fin V'.rank) (Fin q) (AE D)), GlobalTheory.MixModel.adj b ⬝ (G ⬝ (b ⬝ Y)) = G' ⬝ Y :=
    fun Y => by rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc, f3]
  have e4 : ∀ {q : ℕ} (Y : Matrix (Fin r) (Fin q) (AE D)), GlobalTheory.MixModel.adj b ⬝ (G ⬝ (c ⬝ Y)) = 0 := fun Y => by
    rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc, f4, Matrix.zero_mul]
  have e5 : ∀ {q : ℕ} (Y : Matrix (Fin r) (Fin q) (AE D)), GlobalTheory.MixModel.adj c' ⬝ (G ⬝ (c ⬝ Y)) = Y := fun Y => by
    rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc, f5, Matrix.one_mul]
  set Z : Matrix (Fin r) (Fin V'.rank) (AE D) := rat m' ⬝ X ⬝ giA V' with hZ
  set u : Matrix (Fin V.rank) (Fin V.rank) (AE D) :=
    c ⬝ (Z ⬝ (GlobalTheory.MixModel.adj b ⬝ G)) - b ⬝ (GlobalTheory.MixModel.adj Z ⬝ (GlobalTheory.MixModel.adj c ⬝ G)) with hu
  set q : Matrix (Fin V.rank) (Fin V.rank) (AE D) :=
    c ⬝ (Z ⬝ (G' ⬝ (GlobalTheory.MixModel.adj Z ⬝ (GlobalTheory.MixModel.adj c ⬝ G)))) with hq
  have ku : GlobalTheory.MixModel.adj u * G = -(G * u) := by
    simp only [hu, GlobalTheory.MixModel.adj_sub, GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_adj, hG, GlobalTheory.MixModel.adj_gA,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, neg_sub]
  have kq : GlobalTheory.MixModel.adj q * G = G * q := by
    simp only [hq, GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_adj, hG, hG', GlobalTheory.MixModel.adj_gA, Matrix.mul_assoc]
  have kuu : u * u = -q := by
    simp only [hu, hq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, e1, e2, e3, e4, Matrix.mul_zero, sub_zero,
      zero_sub]
  have kuq : u * q = 0 := by
    simp only [hu, hq, Matrix.sub_mul, Matrix.mul_assoc, e1, e4, Matrix.mul_zero, sub_zero]
  have kqu : q * u = 0 := by
    simp only [hu, hq, Matrix.mul_sub, Matrix.mul_assoc, e1, e2, Matrix.mul_zero, sub_zero]
  set N : Matrix (Fin V.rank) (Fin V.rank) (AE D) := 1 + u - half D • q with hN
  have hadjN : GlobalTheory.MixModel.adj N = 1 + GlobalTheory.MixModel.adj u - half D • GlobalTheory.MixModel.adj q := by
    rw [hN, GlobalTheory.MixModel.adj_sub, GlobalTheory.MixModel.adj_add, GlobalTheory.MixModel.adj_one, GlobalTheory.MixModel.adj_smul,
      GlobalTheory.MixModel.cA_half]
  have hunit : GlobalTheory.MixModel.adj N * (gA V * N) = gA V := by
    rw [hadjN, ← Matrix.mul_assoc]
    exact unit_aux (half D) GlobalTheory.MixModel.half_add_half G u q _ _ ku kq kuu kuq kqu
  set n : GA D V := ofMat V N hunit with hn
  have hN1 : mt V n - 1 = u - half D • q := by
    rw [hn, GlobalTheory.MixModel.mt_ofMat, hN]; abel
  have kuc : u ⬝ c = 0 := by
    simp only [hu, Matrix.sub_mul, Matrix.mul_assoc, f1, f4, Matrix.mul_zero, sub_zero]
  have kqc : q ⬝ c = 0 := by
    simp only [hq, Matrix.mul_assoc, f1, Matrix.mul_zero]
  have kcu : (GlobalTheory.MixModel.adj c ⬝ G) ⬝ u = 0 := by
    simp only [hu, Matrix.mul_sub, Matrix.mul_assoc, e1, e2, sub_zero]
  have kcq : (GlobalTheory.MixModel.adj c ⬝ G) ⬝ q = 0 := by
    simp only [hq, Matrix.mul_assoc, e1]
  have kub : u ⬝ b = c ⬝ (Z ⬝ G') := by
    simp only [hu, Matrix.sub_mul, Matrix.mul_assoc, f2, f3, Matrix.mul_zero, sub_zero]
  have kqb : q ⬝ b = 0 := by
    simp only [hq, Matrix.mul_assoc, f2, Matrix.mul_zero]
  have he : (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram).map (incA D) =
      GlobalTheory.MixModel.adj c ⬝ G := GlobalTheory.MixModel.rat_mul _ _
  have hmem : n ∈ NI V C := by
    refine Subgroup.subset_closure ⟨?_, ?_, ?_⟩
    · change (mt V n - 1) ⬝ c = 0
      rw [hN1, Matrix.sub_mul, kuc, Matrix.smul_mul, kqc, smul_zero, sub_zero]
    · rw [he]
      change (GlobalTheory.MixModel.adj c ⬝ G) ⬝ (mt V n - 1) = 0
      rw [hN1, Matrix.mul_sub, kcu, Matrix.mul_smul, kcq, smul_zero, sub_zero]
    · intro x hx
      set xA : Fin V.rank → AE D := fun i => incA D (x i) with hxA
      have hz : GlobalTheory.MixModel.adj c *ᵥ (G *ᵥ xA) = 0 := by
        rw [Matrix.mulVec_mulVec, ← he]
        funext i
        have := congrArg (incA D) (congrFun hx i)
        rw [RingHom.map_mulVec, Pi.zero_apply, map_zero] at this
        exact this
      refine ⟨(Z ⬝ (GlobalTheory.MixModel.adj b ⬝ G)) *ᵥ xA, ?_⟩
      change (mt V n - 1) *ᵥ xA = _
      rw [hN1, Matrix.sub_mulVec, Matrix.smul_mulVec]
      have hu' : u *ᵥ xA = c *ᵥ ((Z ⬝ (GlobalTheory.MixModel.adj b ⬝ G)) *ᵥ xA) := by
        rw [hu, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (M := b), ← Matrix.mulVec_mulVec (M := GlobalTheory.MixModel.adj Z),
          ← Matrix.mulVec_mulVec (M := GlobalTheory.MixModel.adj c), hz, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero,
          Matrix.mulVec_mulVec]
      have hq' : q *ᵥ xA = 0 := by
        rw [hq, ← Matrix.mulVec_mulVec (M := c), ← Matrix.mulVec_mulVec (M := Z), ← Matrix.mulVec_mulVec (M := G'),
          ← Matrix.mulVec_mulVec (M := GlobalTheory.MixModel.adj Z), ← Matrix.mulVec_mulVec (M := GlobalTheory.MixModel.adj c), hz,
          Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
      rw [hu', hq', smul_zero, sub_zero]
      rfl
  refine ⟨⟨n, hmem⟩, ?_⟩
  have hM : (m * adj D C' * V.gram).map (incA D) = rat m ⬝ (GlobalTheory.MixModel.adj c' ⬝ G) := by
    change rat (m * adj D C' * V.gram) = _
    rw [GlobalTheory.MixModel.rat_mul, GlobalTheory.MixModel.rat_mul, Matrix.mul_assoc]
    rfl
  change (m * adj D C' * V.gram).map (incA D) ⬝ (mt V n - 1) ⬝ b = X
  rw [hM, hN1, Matrix.mul_assoc, Matrix.sub_mul, kub, Matrix.smul_mul, kqb, smul_zero, sub_zero, Matrix.mul_assoc,
    Matrix.mul_assoc, e5, hZ, Matrix.mul_assoc, Matrix.mul_assoc, hG', GlobalTheory.MixModel.giA_mul_gA, Matrix.mul_one,
    ← Matrix.mul_assoc, ← GlobalTheory.MixModel.rat_mul, hm', GlobalTheory.MixModel.rat_one, Matrix.one_mul]
end GlobalTheory.UnipMean
