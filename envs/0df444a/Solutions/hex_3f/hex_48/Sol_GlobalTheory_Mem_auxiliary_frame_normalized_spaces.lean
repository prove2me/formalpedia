-- Prove2me | solution 1 for GlobalTheory.Mem.auxiliary_frame_normalized_spaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:54:37.676389+00:00
-- url     : https://prove2.me/submissions/0b72cffc-8028-45a2-9dff-fa70cfd65163

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Theorems.hex_3b.hex_81.Thm_GlobalTheory_Mem_spacesNorm_T
import Theorems.hex_48.hex_45.Thm_GlobalTheory_Mem_diag_pair
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain
open scoped nonZeroDivisors
open DiagSp
variable (R : Ranks) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
  [Algebra F E] (cm : CMData F E) (T : ℕ) (hT : T.Prime) (pz : E) (hpz : star pz * pz = T)
namespace GlobalTheory.Mem
theorem _root_.solution (j : ℕ) (hj : j < R.m) : HasHyperbolicAuxiliaryFrame (spacesNorm R cm T hT pz hpz) j := by
  obtain ⟨a, ha⟩ := R.m_even
  have hr : R.N j + (R.m - 1 - j) = R.rankY j := by
    simp only [Ranks.N, Ranks.rankY, Ranks.r, mul_add, mul_one]; omega
  have hp : pY R j = R.N j + (R.m - 1 - j) / 2 := by
    simp only [pY]; omega
  have h2 : R.N j + 2 * ((R.m - 1 - j) / 2) ≤ R.rankY j := by omega
  have hcut : cut (R.rankY j) (pY R j) = cut (R.rankY j) (R.N j + (R.m - 1 - j) / 2) := by rw [hp]
  have pair : ∀ (a b a' b' : E) (i i' : Fin ((R.m - 1 - j) / 2)),
      diagForm (R.rankY j) (cut _ (pY R j))
        (Pi.single (⟨R.N j + i, by omega⟩ : Fin (R.rankY j)) a +
          Pi.single (⟨R.N j + (R.m - 1 - j) / 2 + i, by omega⟩ : Fin (R.rankY j)) b)
        (Pi.single (⟨R.N j + i', by omega⟩ : Fin (R.rankY j)) a' +
          Pi.single (⟨R.N j + (R.m - 1 - j) / 2 + i', by omega⟩ : Fin (R.rankY j)) b') =
      if i = i' then star a * a' - star b * b' else 0 := by
    intro a b a' b' i i'
    rw [hcut]
    exact diag_pair h2 a b a' b' i i'
  have orthX : ∀ (x : Fin (R.N j) → E) (k k' : Fin (R.rankY j)) (b b' : E), R.N j ≤ k → R.N j ≤ k' →
      diagForm (R.rankY j) (cut _ (pY R j)) (extTo (R.N j) (R.rankY j) x)
        (Pi.single k b + Pi.single k' b') = 0 := by
    intro x k k' b b' hk hk'
    rw [map_add, diag_ext_single _ _ _ x k b hk, diag_ext_single _ _ _ x k' b' hk', add_zero]
  have orthS : ∀ (k k₁ k₂ : Fin (R.rankY j)) (b b₁ b₂ : E), (k : ℕ) ≠ k₁ → (k : ℕ) ≠ k₂ →
      diagForm (R.rankY j) (cut _ (pY R j)) (Pi.single k b) (Pi.single k₁ b₁ + Pi.single k₂ b₂) = 0 := by
    intro k k₁ k₂ b b₁ b₂ h₁ h₂
    rw [map_add, diag_single_single, diag_single_single, if_neg h₁, if_neg h₂, add_zero]
  refine ⟨fun i => Pi.single (⟨R.N j + i, by omega⟩ : Fin (R.rankY j)) (1 : E) +
      Pi.single (⟨R.N j + (R.m - 1 - j) / 2 + i, by omega⟩ : Fin (R.rankY j)) (1 : E),
    fun i => Pi.single (⟨R.N j + i, by omega⟩ : Fin (R.rankY j)) (1 / 2 : E) +
      Pi.single (⟨R.N j + (R.m - 1 - j) / 2 + i, by omega⟩ : Fin (R.rankY j)) (-(1 / 2) : E),
    fun i i' => ?_, fun i i' => ?_, fun i i' => ?_, fun i x => ⟨?_, ?_⟩, fun hev => ?_⟩
  · exact (pair 1 1 1 1 i i').trans (by simp)
  · exact (pair (1 / 2) (-(1 / 2)) (1 / 2) (-(1 / 2)) i i').trans
      (by split_ifs <;> simp [star_neg, star_ofNat])
  · exact (pair 1 1 (1 / 2) (-(1 / 2)) i i').trans (by split_ifs <;> norm_num)
  · exact orthX x _ _ 1 1 (Nat.le_add_right _ _) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · exact orthX x _ _ (1 / 2) (-(1 / 2)) (Nat.le_add_right _ _)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · have hj2 : R.N j + 2 * ((R.m - 1 - j) / 2) < R.rankY j := by
      obtain ⟨b, hb⟩ := hev
      omega
    have hneg : cut (R.rankY j) (pY R j) ⟨R.N j + 2 * ((R.m - 1 - j) / 2), hj2⟩ = true := by
      simp only [cut, decide_eq_true_eq]; omega
    refine ⟨Pi.single (⟨R.N j + 2 * ((R.m - 1 - j) / 2), hj2⟩ : Fin (R.rankY j)) pz, ?_, fun x => ?_,
      fun i => ⟨?_, ?_⟩⟩
    · refine (diag_single_single (R.rankY j) (cut _ (pY R j))
        (⟨R.N j + 2 * ((R.m - 1 - j) / 2), hj2⟩ : Fin (R.rankY j)) _ pz pz).trans ?_
      rw [if_pos rfl, hneg, spacesNorm_T]
      simp only [sgn, if_true, mul_neg, mul_one, neg_mul, hpz]
    · exact diag_ext_single _ _ _ x _ pz (Nat.le_add_right _ _)
    · exact orthS _ (⟨R.N j + i, by omega⟩ : Fin (R.rankY j))
        (⟨R.N j + (R.m - 1 - j) / 2 + i, by omega⟩ : Fin (R.rankY j)) pz 1 1
        (show R.N j + 2 * ((R.m - 1 - j) / 2) ≠ R.N j + i by omega)
        (show R.N j + 2 * ((R.m - 1 - j) / 2) ≠ R.N j + (R.m - 1 - j) / 2 + i by omega)
    · exact orthS _ (⟨R.N j + i, by omega⟩ : Fin (R.rankY j))
        (⟨R.N j + (R.m - 1 - j) / 2 + i, by omega⟩ : Fin (R.rankY j)) pz (1 / 2) (-(1 / 2))
        (show R.N j + 2 * ((R.m - 1 - j) / 2) ≠ R.N j + i by omega)
        (show R.N j + 2 * ((R.m - 1 - j) / 2) ≠ R.N j + (R.m - 1 - j) / 2 + i by omega)
end GlobalTheory.Mem
