-- Prove2me | solution 1 for GlobalTheory.UnipMean.scalar_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:39:04.395003+00:00
-- url     : https://prove2.me/submissions/a466a5c6-569d-4a73-90b3-bf6bc07043d1

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Theorems.hex_bb.hex_87.Thm_GlobalTheory_UnipMean_core_conj
import Theorems.hex_d7.hex_89.Thm_GlobalTheory_UnipMean_IsDualPair_pp
import Theorems.hex_44.hex_d0.Thm_GlobalTheory_UnipMean_IsDualPair_qq
import Theorems.hex_93.hex_76.Thm_GlobalTheory_UnipMean_IsDualPair_pq
import Theorems.hex_01.hex_aa.Thm_GlobalTheory_UnipMean_IsDualPair_qp
import Theorems.hex_4d.hex_4a.Thm_GlobalTheory_UnipMean_rat_levi
import Theorems.hex_f9.hex_52.Thm_GlobalTheory_UnipMean_IsDualPair_exists_levi
import Theorems.hex_4e.hex_4a.Thm_GlobalTheory_UnipMean_IsDualPair_levi_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_UnipMean_Sc_mul
import Theorems.hex_c4.hex_5d.Thm_GlobalTheory_UnipMean_Sc_inv
import Theorems.hex_c9.hex_84.Thm_GlobalTheory_UnipMean_Sc_pow
import Theorems.hex_5c.hex_1a.Thm_GlobalTheory_UnipMean_Sc_unique
import Theorems.hex_4b.hex_56.Thm_GlobalTheory_UnipMean_Sc_of_rat
import Theorems.hex_13.hex_73.Thm_GlobalTheory_UnipMean_rat_mul_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_MixModel_mt_injective
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7} {V W : HSp D} {s : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {μ : Measure (Mx D s V.rank)} {𝓐 : Set (Mx D s V.rank)}
  {C C' : Matrix (Fin W.rank) (Fin s) D.host.E} {L B : Matrix (Fin s) (Fin W.rank) D.host.E}
namespace GlobalTheory.UnipMean
theorem _root_.solution (hω : IsWeilDatumO ψ V W χS χT ω) (hcov : IsCovolOne (ratMx D s V.rank) μ 𝓐)
    (h : IsDualPair W C C' L B) (hiso : adj (rat C) ⬝ (gA W ⬝ rat C) = 0) {g : GA D W} {x : Mx D W.rank W.rank}
    (hx : mt W g = 1 + x) (r1 : x * rat (C * L) = 0) (r2 : rat (C' * B) * x = 0)
    (r3 : x = rat (C * L) * x + x * rat (C' * B) - rat (C * L) * x * rat (C' * B)) {c : ℂ} (hc : c ≠ 0)
    (hs : Sc ψ ω (rat C) μ 𝓐 g c) {f₀ : WO V W → ℂ} (hf₀ : IsThetaFunO ψ V W f₀) (h0 : meanL (rat C) μ 𝓐 f₀ ≠ 0) :
    c = 1 := by
  have hpp : rat (C * L) * rat (C * L) = rat (C * L) := by rw [rat_mul_sq, h.pp]
  have hqq : rat (C' * B) * rat (C' * B) = rat (C' * B) := by rw [rat_mul_sq, h.qq]
  have hpq : rat (C * L) * rat (C' * B) = 0 := by rw [rat_mul_sq, h.pq, rat_zero]
  have hqp : rat (C' * B) * rat (C * L) = 0 := by rw [rat_mul_sq, h.qp, rat_zero]
  have levi_sc : ∀ {t t' : D.host.E}, star t = t → star t' = t' → t * t' = 1 → ∃ a : GA D W,
      mt W a = levi (incA D t) (incA D t') (rat (C * L)) (rat (C' * B)) ∧ Sc ψ ω (rat C) μ 𝓐 a 1 := by
    intro t t' ht ht' htt
    obtain ⟨a, ha, ma⟩ := h.exists_levi ht ht' htt
    refine ⟨a, ma.trans (rat_levi _ _ _ _), Sc_of_rat hω hcov hiso ha htt ?_⟩
    rw [ma, ← rat_mul, h.levi_mul, rat_smul]
  have e2 : star (2 : D.host.E) = 2 := by simp
  have e3 : star (3 : D.host.E) = 3 := by simp
  have e2' : star (1 / 2 : D.host.E) = 1 / 2 := by simp
  have e3' : star (1 / 3 : D.host.E) = 1 / 3 := by simp
  obtain ⟨a, ma, Sa⟩ := levi_sc e2 e2' (by norm_num)
  obtain ⟨b, mb, Sb⟩ := levi_sc e3 e3' (by norm_num)
  have hh2 : (2 : AE D) * incA D (1 / 2) = 1 := by
    rw [show (2 : AE D) = incA D 2 from (map_ofNat (incA D) 2).symm, ← map_mul]
    norm_num
  have hh3 : (3 : AE D) * incA D (1 / 3) = 1 := by
    rw [show (3 : AE D) = incA D 3 from (map_ofNat (incA D) 3).symm, ← map_mul]
    norm_num
  obtain ⟨c4, c9⟩ := core_conj (K := AE D) ((Units.coeHom (Mx D W.rank W.rank)).comp (matHom W)) (mt_injective W) hpp hqq hpq hqp
    r1 r2 r3 hx (map_ofNat (incA D) 2) hh2 (map_ofNat (incA D) 3) hh3 ma mb
  generalize hz : (g * g)⁻¹ * (a * g * a⁻¹) = z at c4 c9
  have Sz : Sc ψ ω (rat C) μ 𝓐 z ((c * c)⁻¹ * (1 * c * 1⁻¹)) := by
    rw [← hz]
    exact ((hs.mul hω hs).inv hω (mul_ne_zero hc hc)).mul hω ((Sa.mul hω hs).mul hω (Sa.inv hω one_ne_zero))
  have hd : (c * c)⁻¹ * (1 * c * 1⁻¹) = c⁻¹ := by field_simp
  rw [hd] at Sz
  have d4 : 1 * c⁻¹ * 1⁻¹ = c⁻¹ ^ 4 := by
    have := (Sa.mul hω Sz).mul hω (Sa.inv hω one_ne_zero)
    rw [c4] at this
    exact this.unique (Sz.pow hω 4) hf₀ h0
  have d9 : 1 * c⁻¹ * 1⁻¹ = c⁻¹ ^ 9 := by
    have := (Sb.mul hω Sz).mul hω (Sb.inv hω one_ne_zero)
    rw [c9] at this
    exact this.unique (Sz.pow hω 9) hf₀ h0
  simp only [one_mul, inv_one, mul_one] at d4 d9
  have hi : c⁻¹ ≠ 0 := inv_ne_zero hc
  have d3 : c⁻¹ ^ 3 = 1 := mul_left_cancel₀ hi (by rw [mul_one, ← pow_succ']; exact d4.symm)
  have : c⁻¹ = 1 := by rw [d9, show 9 = 3 * 3 from rfl, pow_mul, d3, one_pow]
  exact inv_eq_one.1 this
end GlobalTheory.UnipMean
