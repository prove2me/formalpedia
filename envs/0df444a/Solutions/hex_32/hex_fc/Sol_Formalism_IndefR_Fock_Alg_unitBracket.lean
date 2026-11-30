-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.unitBracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:01:18.212747+00:00
-- url     : https://prove2.me/submissions/06e86f7f-70c3-47e5-9c47-379c9bc55f1c

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_3b.hex_00.Thm_Formalism_IndefR_Fock_Alg_onb_data
import Theorems.hex_56.hex_cf.Thm_Formalism_IndefR_Fock_Alg_eM_eq
import Theorems.hex_24.hex_f4.Thm_Formalism_IndefR_Fock_Alg_tt_smul_left
import Theorems.hex_c1.hex_b6.Thm_Formalism_IndefR_Fock_Alg_tt_smul_right
import Theorems.hex_be.hex_6d.Thm_Formalism_IndefR_Fock_Alg_tt_JJ
import Theorems.hex_41.hex_94.Thm_Formalism_IndefR_Fock_Alg_tt_swap
import Theorems.hex_5f.hex_e3.Thm_Formalism_IndefR_Fock_Alg_J_unit
import Theorems.hex_4f.hex_3c.Thm_Formalism_IndefR_Fock_Alg_tt_unit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution : UnitBracket := by
  unfold UnitBracket
  intro m n pS pT GS sS BS GT sT BT ξ hS hT hre him
  obtain ⟨εS, hεS, hS1, hS2, hsS, hGS, hGSi, hSS, hS2', hSG, hS3⟩ := onb_data hS
  obtain ⟨εT, hεT, hT1, hT2, hsT, hGT, hGTi, hTT, hTG2, hTG, hT3⟩ := onb_data hT
  have hJ : ∀ z w : Matrix (Fin m) (Fin n) ℂ, tt GS GT (cplxO sS sT z) (cplxO sS sT w) = tt GS GT z w :=
    fun z w => tt_JJ hSS hS3 hTG2 z w
  have hL : ∀ z w : Matrix (Fin m) (Fin n) ℂ,
      tt GS GT (cplxO sS sT z) w = Complex.I * tt GS GT (sT * z * sS) w := by
    intro z w
    unfold cplxO
    rw [tt_smul_left]
  have hR : ∀ z w : Matrix (Fin m) (Fin n) ℂ,
      tt GS GT z (cplxO sS sT w) = -Complex.I * tt GS GT (sT * z * sS) w := by
    intro z w
    unfold cplxO
    rw [tt_smul_right, tt_swap hS3 hTG]
    congr 1
    first | simp | rfl
  refine ⟨fun i c => J_unit hS hT i c, fun i c i' c' => ?_, fun z w => ?_⟩
  · have hu : sT * unitMap BS BT i c * sS =
        (if PosF pS pT i c then (1 : ℂ) else -1) • unitMap BS BT i c := by
      have e := J_unit hS hT i c
      unfold cplxO at e
      calc sT * unitMap BS BT i c * sS
          = ((-Complex.I) * Complex.I) • (sT * unitMap BS BT i c * sS) := by
            rw [show (-Complex.I) * Complex.I = 1 by simp, one_smul]
        _ = (-Complex.I) • (Complex.I • (sT * unitMap BS BT i c * sS)) := by rw [smul_smul]
        _ = (-Complex.I) • ((if PosF pS pT i c then Complex.I else -Complex.I) • unitMap BS BT i c) := by
            rw [e]
        _ = (if PosF pS pT i c then (1 : ℂ) else -1) • unitMap BS BT i c := by
            rw [smul_smul]
            congr 1
            split_ifs <;> simp
    unfold brk
    simp only [eM_eq, hJ, hL, hR]
    rw [hu, tt_smul_left, tt_unit hS hT i c i' c']
    by_cases hic : i = i' ∧ c = c'
    · rw [if_pos hic, if_pos hic]
      by_cases hP : PosF pS pT i c
      · simp only [hP, if_true]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hre] <;> ring
      · simp only [hP, if_false]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hre] <;> ring
    · rw [if_neg hic, if_neg hic]
      simp
  · unfold brkPP
    simp only [eM_eq, hJ, hL, hR]
    rw [neg_mul, mul_neg, Complex.neg_re]
    push_cast
    ring
end Formalism.IndefR.Fock.Alg
