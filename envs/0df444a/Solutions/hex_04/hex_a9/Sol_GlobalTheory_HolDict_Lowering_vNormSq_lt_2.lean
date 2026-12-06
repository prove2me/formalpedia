-- Prove2me | solution 2 for GlobalTheory.HolDict.Lowering.vNormSq_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:36.968275+00:00
-- url     : https://prove2.me/submissions/d1123f7d-5567-484b-a1c7-25a60d4701fb

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmoduleStatement
import Definitions.hex_dc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLtStatement
import Definitions.hex_71.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKtypeHolomorphicKilledByLoweringRoots
import Theorems.hex_54.hex_d8.Thm_GlobalTheory_HolDict_Lowering_sum_root_mul
import Theorems.hex_8e.hex_27.Thm_GlobalTheory_HolDict_Lowering_cone_nonneg
import Theorems.hex_20.hex_58.Thm_GlobalTheory_HolDict_Lowering_rhoC_anti
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Lowering
open Formalism.REAL
variable {n : ℕ}
namespace GlobalTheory.HolDict.Lowering
theorem _root_.solution (p : ℕ) (ε : Fin n → Bool) (hε : ∀ a, ε a = decide ((a : ℕ) < p)) (Λ μ : Fin n → ℝ)
    (hΛ : ∀ i j, i < j → ε i = ε j → Λ j ≤ Λ i) (hμ : ∀ i j, i < j → ε i = ε j → μ j ≤ μ i)
    (hV : ∀ a c : Fin n, ε a = true → ε c = false → vNormSq ε (Λ - root a c) < vNormSq ε Λ)
    (a c : Fin n) (ha : ε a = true) (hc : ε c = false) (hd : CDom ε (μ + root a c) Λ) :
    vNormSq ε μ < vNormSq ε Λ := by
  obtain ⟨co, hco, hd⟩ := hd
  have hap : (a : ℕ) < p := by simpa [hε a] using ha
  have hcp : p ≤ (c : ℕ) := by simpa [hε c] using hc
  let a0 : Fin n := ⟨p - 1, by have := c.2; omega⟩
  let c0 : Fin n := ⟨p, by have := c.2; omega⟩
  have ha0v : (a0 : ℕ) = p - 1 := rfl
  have hc0v : (c0 : ℕ) = p := rfl
  have ha0 : ε a0 = true := by rw [hε]; simp only [decide_eq_true_eq]; omega
  have hc0 : ε c0 = false := by rw [hε]; simp only [decide_eq_false_iff_not]; omega
  set L : Fin n → ℝ := Λ + (2 : ℝ) • rhoC ε with hL
  set M : Fin n → ℝ := μ + (2 : ℝ) • rhoC ε with hM
  set γ : Fin n → ℝ := ∑ i, ∑ j, (co i j : ℝ) • root i j with hγ
  have hδ : ∀ k, L k - M k = root a c k + γ k := by
    intro k
    have := congrFun hd k
    simp only [hL, hM, Pi.add_apply, Pi.sub_apply] at this ⊢
    linarith
  have hN : ∀ i j, i < j → ε i = ε j → (L + M) j ≤ (L + M) i := by
    intro i j hij h
    have := hΛ i j hij h
    have := hμ i j hij h
    have := rhoC_anti ε i j hij h
    simp only [hL, hM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hgap : 1 < L a0 - L c0 := by
    have h1 := hV a0 c0 ha0 hc0
    have hne : a0 ≠ c0 := fun h => by rw [h, hc0] at ha0; exact absurd ha0 (by simp)
    have h2 : vNormSq ε (Λ - root a0 c0) = vNormSq ε Λ - 2 * ∑ i, root a0 c0 i * L i
        + ∑ i, root a0 c0 i * root a0 c0 i := by
      simp only [vNormSq, nsq, dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hL, Pi.add_apply, Pi.sub_apply]
      ring
    rw [sum_root_mul, sum_root_mul] at h2
    have h3 : root a0 c0 a0 - root a0 c0 c0 = 2 := by
      simp [root, Pi.single_apply, hne, hne.symm]; norm_num
    linarith
  have h1 : vNormSq ε Λ - vNormSq ε μ = ∑ k, root a c k * (L + M) k + ∑ k, γ k * (L + M) k := by
    simp only [vNormSq, nsq, dot, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hL, ← hM, ← add_mul, ← hδ, Pi.add_apply]
    ring
  rw [sum_root_mul] at h1
  have h2 := cone_nonneg ε co hco _ hN
  have h3 : (L + M) a0 ≤ (L + M) a := by
    rcases eq_or_lt_of_le (show a ≤ a0 by rw [Fin.le_def]; omega) with h | h
    · rw [h]
    · exact hN _ _ h (ha.trans ha0.symm)
  have h4 : (L + M) c ≤ (L + M) c0 := by
    rcases eq_or_lt_of_le (show c0 ≤ c by rw [Fin.le_def]; omega) with h | h
    · rw [h]
    · exact hN _ _ h (hc0.trans hc.symm)
  have h5 : γ c0 - γ a0 ≥ 0 := by
    have := cone_nonneg ε co hco (fun k => root c0 a0 k) (by
      intro i j hij h
      have hi : i ≠ a0 := by
        rintro rfl
        have : ε j = true := h.symm.trans ha0
        rw [hε] at this
        simp only [decide_eq_true_eq] at this
        rw [Fin.lt_def] at hij
        omega
      have hj : j ≠ c0 := by
        rintro rfl
        have : ε i = false := h.trans hc0
        rw [hε] at this
        simp only [decide_eq_false_iff_not] at this
        rw [Fin.lt_def] at hij
        omega
      simp only [root, Pi.sub_apply, Pi.single_apply, if_neg hi, if_neg hj]
      split_ifs <;> norm_num)
    simp only [mul_comm _ (root c0 a0 _)] at this
    rw [sum_root_mul] at this
    exact this
  have h6 : root a c a0 ≤ 1 := by
    simp only [root, Pi.sub_apply, Pi.single_apply]; split_ifs <;> norm_num
  have h7 : -1 ≤ root a c c0 := by
    simp only [root, Pi.sub_apply, Pi.single_apply]; split_ifs <;> norm_num
  have h8 := hδ a0
  have h9 := hδ c0
  simp only [Pi.add_apply] at h1 h2 h3 h4 ⊢
  linarith
end GlobalTheory.HolDict.Lowering
