-- Prove2me | solution 1 for GlobalTheory.InvPairingTensor.exists_finiteDimensional_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:28:51.799124+00:00
-- url     : https://prove2.me/submissions/148592ea-0141-4d21-ad9a-5cd8d6fe3b5c

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMemStatement
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearMapTensorOfPairing
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Theorems.hex_06.hex_2a.Thm_GlobalTheory_InvPairingTensor_exists_real_parts
import Theorems.hex_05.hex_48.Thm_GlobalTheory_InvPairingTensor_inner_act_skew
import Theorems.hex_b3.hex_4c.Thm_GlobalTheory_InvPairingTensor_exists_frame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cb.hex_09.Thm_GlobalTheory_PairingTensor_contrL_tmul
import Theorems.hex_9b.hex_4a.Thm_GlobalTheory_PairingTensor_contrR_tmul
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_T_fockOperators_lie_representation_commute
import Theorems.hex_38.hex_94.Thm_GlobalTheory_T_fock_polynomials_locallyFinite_rationalWeights
import Theorems.hex_ee.hex_75.Thm_P2M_GlobalTheory_T_exists_finiteDimensional_forall_map_mem__62c8cf50ff25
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
attribute [local simp] GlobalTheory.PairingTensor.contrL_tmul
attribute [local simp] GlobalTheory.PairingTensor.contrR_tmul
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta GlobalTheory.PairingTensor Matrix
open GlobalTheory GlobalTheory.InvPairingTensor
variable {p q : ℕ}
namespace GlobalTheory.InvPairingTensor
theorem _root_.solution {r s : ℕ} {T₂ : GrpData r s} (R₂ : DSRep T₂)
    (hA : AdmGK R₂.HK) {N : Type} [AddCommGroup N] [Module ℂ N]
    (B : Pol p q r s →ₗ[ℂ] R₂.HK.V →ₛₗ[starRingEnd ℂ] N)
    (hB : ∀ Z ∈ upq r s, ∀ P y, B (fockAct2 p q r s Z P) y + B P (R₂.HK.act Z y) = 0)
    (P : Pol p q r s) :
    ∃ E : Submodule ℂ R₂.HK.V, FiniteDimensional ℂ E ∧
      ∀ y, (∀ x ∈ E, inner ℂ (R₂.ι y) (R₂.ι x) = 0) → B P y = 0 := by
  classical
  obtain ⟨⟨W, hWfd, hPW, hWK⟩, -⟩ := (GlobalTheory.T.fock_polynomials_locallyFinite_rationalWeights p q r s).2 P
  have hwt : ∀ v ∈ W, v ∈ ⨆ μ : Ix r s → ℚ, wtSub (fockAct2 p q r s) μ :=
    fun v _ => ((GlobalTheory.T.fock_polynomials_locallyFinite_rationalWeights p q r s).2 v).2
  have hlie : IsKLieAct (fockAct2 p q r s) := by
    unfold IsKLieAct
    intro Y Z _ _
    exact (GlobalTheory.T.fockOperators_lie_representation_commute p q r s).2.2.1 Y Z
  obtain ⟨E, hEfd, hE⟩ :=
    GlobalTheory.T.exists_finiteDimensional_forall_map_mem' r s R₂.HK hA (Pol p q r s) (fockAct2 p q r s) hlie W hWfd hWK hwt
  refine ⟨E, hEfd, fun y hy => ?_⟩
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  obtain ⟨Y, hYfd, hyY, hYK⟩ := R₂.HK.kfin y
  haveI := hYfd
  obtain ⟨n, b, hbY, hfr⟩ := exists_frame R₂.ι R₂.ι_inj Y
  let φ : Pol p q r s →ₗ[ℂ] R₂.HK.V :=
    { toFun := fun Q => ∑ j, l (B Q (b j)) • b j
      map_add' := fun Q Q' => by
        simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c Q => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          mul_smul] }
  have hφ : ∀ Q, φ Q = ∑ j, l (B Q (b j)) • b j := fun Q => rfl
  have hφY : ∀ Q, φ Q ∈ Y := fun Q => by
    rw [hφ]
    exact Y.sum_mem fun j _ => Y.smul_mem _ (hbY j)
  have hrep : ∀ Q, ∀ z ∈ Y, inner ℂ (R₂.ι z) (R₂.ι (φ Q)) = l (B Q z) := by
    intro Q z hz
    conv_rhs => rw [← hfr z hz]
    rw [hφ]
    simp only [map_sum, map_smul, LinearMap.map_smulₛₗ, inner_sum, inner_smul_right, smul_eq_mul,
      inner_conj_symm]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hsep : ∀ u ∈ Y, ∀ u' ∈ Y,
      (∀ z ∈ Y, inner ℂ (R₂.ι z) (R₂.ι u) = inner ℂ (R₂.ι z) (R₂.ι u')) → u = u' := by
    intro u hu u' hu' h
    have h0 := h (u - u') (Y.sub_mem hu hu')
    rw [← sub_eq_zero, ← inner_sub_right, ← map_sub, inner_self_eq_zero, ← map_zero R₂.ι] at h0
    exact sub_eq_zero.mp (R₂.ι_inj h0)
  have hequ1 : ∀ Z ∈ upq r s, IsKC Z → ∀ Q, φ (fockAct2 p q r s Z Q) = R₂.HK.act Z (φ Q) := by
    intro Z hZ hKZ Q
    refine hsep _ (hφY _) _ (hYK Z hKZ _ (hφY Q)) fun z hz => ?_
    rw [hrep _ z hz, eq_neg_of_add_eq_zero_left (hB Z hZ Q z), map_neg,
      ← hrep Q _ (hYK Z hKZ z hz)]
    exact (eq_neg_of_add_eq_zero_left (inner_act_skew R₂ hZ z (φ Q))).symm
  have hequ : ∀ Z, IsKC Z → ∀ Q, φ (fockAct2 p q r s Z Q) = R₂.HK.act Z (φ Q) := by
    intro Z hKZ Q
    obtain ⟨X1, Y1, hX1, hY1, hK, rfl⟩ := exists_real_parts Z
    obtain ⟨hKX, hKY⟩ := hK hKZ
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hequ1 X1 hX1 hKX,
      hequ1 Y1 hY1 hKY]
  have hφE : φ P ∈ E := hE φ hequ P hPW
  rw [← hrep P y hyY]
  exact hy _ hφE
end GlobalTheory.InvPairingTensor
