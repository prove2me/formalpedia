-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.ip_opPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:42:09.175531+00:00
-- url     : https://prove2.me/submissions/eaa80e06-a411-46eb-b1c5-dd3d938c3089

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_62.hex_2e.Thm_Formalism_IndefR_Fock_Alg_opPow_mem
import Theorems.hex_23.hex_61.Thm_Formalism_IndefR_Fock_Alg_opPow_zero
import Theorems.hex_9a.hex_8e.Thm_Formalism_IndefR_Fock_Alg_opPow_add_single
import Theorems.hex_32.hex_ea.Thm_Formalism_IndefR_Fock_Alg_aM_opPow
import Theorems.hex_88.hex_40.Thm_Formalism_IndefR_Fock_Alg_ip_zero_left
import Theorems.hex_b3.hex_27.Thm_Formalism_IndefR_Fock_Alg_ip_smul_right
import Theorems.hex_e0.hex_fb.Thm_Formalism_IndefR_Fock_Alg_fct_add_single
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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


section
noncomputable section
open Formalism.IndefR.Datum Matrix
namespace Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
section CCRAlg
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
end CCRAlg
section Norm
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
  {ip : (X → ℂ) → (X → ℂ) → ℂ}
private theorem sub_single_add_lemma_2 (β : ι →₀ ℕ) (a : ι) (h : β a ≠ 0) :
    β - Finsupp.single a 1 + Finsupp.single a 1 = β := by
  ext k
  by_cases hk : a = k
  · subst hk
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same]
    omega
  · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply, if_neg hk]
    omega
end Norm
section Mat
variable {m n : ℕ}
end Mat
end Formalism.IndefR.Fock.Alg
end
end

set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
  {ip : (X → ℂ) → (X → ℂ) → ℂ}
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (hvac : ∀ i, aM i v = 0) (hs : IsSesq Sm ip)
    (hMP : ∀ i f g, f ∈ Sm → g ∈ Sm → ip (aM i f) g = ip f (aP i g))
    (hPM : ∀ i f g, f ∈ Sm → g ∈ Sm → ip (aP i f) g = ip f (aM i g)) (s : Multiset ι) :
    ∀ β : ι →₀ ℕ, ip (opPow aP (Multiset.toFinsupp s) v) (opPow aP β v) =
      if Multiset.toFinsupp s = β then (fct β : ℂ) * ip v v else 0 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro β
    rw [Multiset.toFinsupp_zero, opPow_zero]
    by_cases hβ : (0 : ι →₀ ℕ) = β
    · rw [if_pos hβ, ← hβ, opPow_zero]
      simp [fct]
    · rw [if_neg hβ]
      obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hβ (Finsupp.ext fun k => (hc k).symm)
      rw [← sub_single_add_lemma_2 β j hj, opPow_add_single h hv, ← hMP j v _ hv (opPow_mem h hv _), hvac j,
        ip_zero_left hs h.zero_mem (opPow_mem h hv _)]
  | @cons a t ih =>
    intro β
    have e : Multiset.toFinsupp (a ::ₘ t) = Multiset.toFinsupp t + Finsupp.single a 1 := by
      rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, add_comm]
    rw [e, opPow_add_single h hv, hPM a _ _ (opPow_mem h hv _) (opPow_mem h hv _), aM_opPow h hv a (hvac a),
      ip_smul_right hs h.zero_mem _ (opPow_mem h hv _) (opPow_mem h hv _), ih, map_natCast]
    by_cases hβa : β a = 0
    · rw [hβa, Nat.cast_zero, zero_mul, if_neg]
      intro hc
      have := congrArg (fun f => f a) hc
      simp [hβa] at this
    · have hd := sub_single_add_lemma_2 β a hβa
      by_cases ht : Multiset.toFinsupp t = β - Finsupp.single a 1
      · rw [if_pos ht, if_pos (by rw [ht, hd])]
        conv_rhs => rw [← hd, fct_add_single]
        have e' : (((β - Finsupp.single a 1 : ι →₀ ℕ) a + 1 : ℕ) : ℂ) = ((β a : ℕ) : ℂ) := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hβa)]
        rw [Nat.cast_mul, e', mul_assoc]
      · rw [if_neg ht, if_neg, mul_zero]
        intro hc
        apply ht
        rw [← hc, add_tsub_cancel_right]
end Formalism.IndefR.Fock.Alg
