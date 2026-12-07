-- Prove2me | Definitions.hex_80.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicProjectionUnitaryInvEq
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicProjectionUnitaryInvEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T20:54:34.6192+00:00
-- url     : https://prove2.me/theorems/807dba57-35e9-528e-a44b-d81135ad8e22
-- title:
--   Witt Anisotropic Projection Unitary Inv Eq
-- statement:
--   Definitions and structural lemmas for Witt Anisotropic Projection Unitary Inv Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittAnisotropicProjectionUnitaryInvEq.lean

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_3e.hex_c9.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclAnisotropic
import Theorems.hex_c0.hex_6f.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclX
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
import Theorems.hex_3b.hex_83.Thm_GlobalTheory_MixModel_mt_inv
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_a6.hex_e7.Thm_GlobalTheory_MixModel_mt_unitary
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_71.hex_8d.Thm_GlobalTheory_MixPer_exists_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.JacProj
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
theorem coords {m : ℕ} (v : Mx D S.rank m) :
    v = d.jX ⬝ (d.pX ⬝ v) + d.j0 ⬝ (d.p0 ⬝ v) + d.jY ⬝ (d.pY ⬝ v) := by
  conv_lhs => rw [← Matrix.one_mul v, ← d.sum_eq_one]
  simp only [Matrix.add_mul, Matrix.mul_assoc]
theorem pY_inv (g : GA D S) : d.pY ⬝ mt S g⁻¹ = adj (mt S g ⬝ d.jX) ⬝ gA S := by
  rw [mt_inv, d.pY_eq, adj_mul]
  simp only [Matrix.mul_assoc, gA_giA_cancel]
theorem witt_anisotropic_projection_unitary_inv_eq (g : GA D S) : d.p0 ⬝ mt S g⁻¹ = giA S₀ ⬝ (adj (mt S g ⬝ d.j0) ⬝ gA S) := by
  rw [mt_inv, d.p0_eq, adj_mul]
  simp only [Matrix.mul_assoc, gA_giA_cancel]
def Keeps (g : GA D S) : Prop :=
  d.p0 ⬝ (mt S g ⬝ d.jX) = 0 ∧ d.pY ⬝ (mt S g ⬝ d.jX) = 0 ∧ d.pY ⬝ (mt S g ⬝ d.j0) = 0
theorem expand {k m : ℕ} (Q : Mx D k S.rank) (A B : Mx D S.rank S.rank) (v : Mx D S.rank m) :
    Q ⬝ ((A * B) ⬝ v) = Q ⬝ (A ⬝ d.jX) ⬝ (d.pX ⬝ (B ⬝ v)) + Q ⬝ (A ⬝ d.j0) ⬝ (d.p0 ⬝ (B ⬝ v)) +
      Q ⬝ (A ⬝ d.jY) ⬝ (d.pY ⬝ (B ⬝ v)) := by
  conv_lhs => rw [← Matrix.mul_one A, ← d.sum_eq_one]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
theorem keeps_jX {g : GA D S} (h : Keeps d g) : mt S g ⬝ d.jX = d.jX ⬝ (d.pX ⬝ (mt S g ⬝ d.jX)) := by
  have e := coords d (mt S g ⬝ d.jX)
  rw [h.1, h.2.1] at e
  simpa only [Matrix.mul_zero, add_zero] using e
theorem preserves_flag_anisotropic_action {g : GA D S} (h : Keeps d g) :
    mt S g ⬝ d.j0 = d.jX ⬝ (d.pX ⬝ (mt S g ⬝ d.j0)) + d.j0 ⬝ (d.p0 ⬝ (mt S g ⬝ d.j0)) := by
  have e := coords d (mt S g ⬝ d.j0)
  rw [h.2.2] at e
  simpa only [Matrix.mul_zero, add_zero] using e
theorem keeps_unitary {g : GA D S} (h : Keeps d g) :
    adj (d.p0 ⬝ (mt S g ⬝ d.j0)) ⬝ (gA S₀ ⬝ (d.p0 ⬝ (mt S g ⬝ d.j0))) = gA S₀ := by
  have hXX : ∀ {k : ℕ} (M : Mx D ρ k), adj d.jX ⬝ (gA S ⬝ (d.jX ⬝ M)) = 0 := fun M => by
    rw [← Matrix.mul_assoc (gA S), ← Matrix.mul_assoc, d.gram_XX, Matrix.zero_mul]
  have hX0 : ∀ {k : ℕ} (M : Mx D S₀.rank k), adj d.jX ⬝ (gA S ⬝ (d.j0 ⬝ M)) = 0 := fun M => by
    rw [← Matrix.mul_assoc (gA S), ← Matrix.mul_assoc, d.wittDecomp_gram_X_anisotropic, Matrix.zero_mul]
  have h0X : ∀ {k : ℕ} (M : Mx D ρ k), adj d.j0 ⬝ (gA S ⬝ (d.jX ⬝ M)) = 0 := fun M => by
    rw [← Matrix.mul_assoc (gA S), ← Matrix.mul_assoc, d.gram_0X, Matrix.zero_mul]
  have h00 : ∀ {k : ℕ} (M : Mx D S₀.rank k), adj d.j0 ⬝ (gA S ⬝ (d.j0 ⬝ M)) = gA S₀ ⬝ M := fun M => by
    rw [← Matrix.mul_assoc (gA S), ← Matrix.mul_assoc, d.gram_00]
  have hu : adj (mt S g ⬝ d.j0) ⬝ (gA S ⬝ (mt S g ⬝ d.j0)) = gA S₀ := by
    calc adj (mt S g ⬝ d.j0) ⬝ (gA S ⬝ (mt S g ⬝ d.j0))
        = adj d.j0 ⬝ ((adj (mt S g) * (gA S * mt S g)) ⬝ d.j0) := by
          rw [adj_mul]; simp only [Matrix.mul_assoc]
      _ = gA S₀ := by rw [mt_unitary, d.gram_00]
  rw [preserves_flag_anisotropic_action d h] at hu
  generalize d.pX ⬝ (mt S g ⬝ d.j0) = P at hu
  generalize d.p0 ⬝ (mt S g ⬝ d.j0) = C at hu ⊢
  simpa only [adj_add, adj_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hXX, hX0, h0X, h00,
    Matrix.mul_zero, zero_add, add_zero] using hu
theorem keeps_mul {g g' : GA D S} (h : Keeps d g) (h' : Keeps d g') : Keeps d (g * g') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mt_mul, expand, h.1, h'.1, h'.2.1]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [mt_mul, expand, h.2.1, h'.1, h'.2.1]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [mt_mul, expand, h.2.1, h.2.2, h'.2.2]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
theorem keeps_inv {g : GA D S} (h : Keeps d g) : Keeps d g⁻¹ := by
  obtain ⟨P, hP⟩ : ∃ P : Mx D ρ ρ, mt S g ⬝ d.jX = d.jX ⬝ P := ⟨_, keeps_jX d h⟩
  obtain ⟨P', C, hC⟩ : ∃ (P' : Mx D ρ S₀.rank) (C : Mx D S₀.rank S₀.rank), mt S g ⬝ d.j0 = d.jX ⬝ P' + d.j0 ⬝ C := ⟨_, _, preserves_flag_anisotropic_action d h⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, witt_anisotropic_projection_unitary_inv_eq, hC]
    simp only [adj_add, adj_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, d.gram_XX, d.gram_0X,
      Matrix.mul_zero, add_zero]
  · rw [← Matrix.mul_assoc, pY_inv, hP]
    simp only [adj_mul, Matrix.mul_assoc, d.gram_XX, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, pY_inv, hP]
    simp only [adj_mul, Matrix.mul_assoc, d.wittDecomp_gram_X_anisotropic, Matrix.mul_zero]
theorem preserves_flag_anisotropic_block_one_inv {g : GA D S} (h : Keeps d g) (h1 : d.p0 ⬝ (mt S g ⬝ d.j0) = 1) : d.p0 ⬝ (mt S g⁻¹ ⬝ d.j0) = 1 := by
  have e := preserves_flag_anisotropic_action d h
  rw [h1, Matrix.mul_one] at e
  obtain ⟨P, hP⟩ : ∃ P : Mx D ρ S₀.rank, mt S g ⬝ d.j0 = d.jX ⬝ P + d.j0 := ⟨_, e⟩
  rw [← Matrix.mul_assoc, witt_anisotropic_projection_unitary_inv_eq, hP]
  simp only [adj_add, adj_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, d.wittDecomp_gram_X_anisotropic, d.gram_00,
    Matrix.mul_zero, zero_add]
  exact giA_mul_gA S₀
theorem keeps_one : Keeps d 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [mt_one, Matrix.one_mul]
  · exact d.p0_jX
  · exact d.pY_jX
  · exact d.pY_j0
def keepSub : Subgroup (GA D S) where
  carrier := {g | Keeps d g}
  one_mem' := keeps_one d
  mul_mem' := keeps_mul d
  inv_mem' := keeps_inv d
def keepSub1 : Subgroup (GA D S) where
  carrier := {g | Keeps d g ∧ d.p0 ⬝ (mt S g ⬝ d.j0) = 1}
  one_mem' := ⟨keeps_one d, by rw [mt_one, Matrix.one_mul, HypDec.p0_j0]⟩
  mul_mem' := fun {a b} ha hb => ⟨keeps_mul d ha.1 hb.1, by
    rw [mt_mul, expand, ha.1.1, ha.2, hb.1.2.2, hb.2]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.one_mul]⟩
  inv_mem' := fun {a} ha => ⟨keeps_inv d ha.1, preserves_flag_anisotropic_block_one_inv d ha.1 ha.2⟩
theorem flag_le : flagN d ≤ keepSub1 d := by
  intro n hn
  obtain ⟨T, b, -, hX, h0⟩ := exists_blocks d hn
  have eX : ∀ {k : ℕ} (Q : Mx D k S.rank), Q ⬝ (mt S n ⬝ d.jX) = Q ⬝ d.jX + Q ⬝ d.jX ⬝ T := fun Q => by
    rw [hX, Matrix.mul_add, Matrix.mul_assoc]
  have e0 : ∀ {k : ℕ} (Q : Mx D k S.rank), Q ⬝ (mt S n ⬝ d.j0) = Q ⬝ d.j0 + Q ⬝ d.jX ⬝ b := fun Q => by
    rw [h0, Matrix.mul_add, Matrix.mul_assoc]
  show (_ ∧ _ ∧ _) ∧ _
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [eX, d.p0_jX, Matrix.zero_mul, add_zero]
  · rw [eX, d.pY_jX, Matrix.zero_mul, add_zero]
  · rw [e0, d.pY_j0, d.pY_jX, Matrix.zero_mul, add_zero]
  · rw [e0, d.p0_j0, d.p0_jX, Matrix.zero_mul, add_zero]
theorem range_le : d.emb0.range ≤ keepSub d := by
  rintro _ ⟨h, rfl⟩
  show _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [d.wittDecomp_anisotropicEmbedding_inclX, d.p0_jX]
  · rw [d.wittDecomp_anisotropicEmbedding_inclX, d.pY_jX]
  · rw [d.wittDecomp_anisotropicEmbedding_inclAnisotropic, ← Matrix.mul_assoc, d.pY_j0, Matrix.zero_mul]
theorem jac_le : (flagN d ⊔ d.emb0.range : Subgroup (GA D S)) ≤ keepSub d :=
  sup_le (fun _ hg => (flag_le d hg).1) (range_le d)
def proj (g : (flagN d ⊔ d.emb0.range : Subgroup (GA D S))) : GA D S₀ :=
  ofMat S₀ (d.p0 ⬝ (mt S g.1 ⬝ d.j0)) (keeps_unitary d (jac_le d g.2))
end GlobalTheory.JacProj


