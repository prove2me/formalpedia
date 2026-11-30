-- Prove2me | solution 1 for GlobalTheory.HenselSU.exists_unitary_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:58.671389+00:00
-- url     : https://prove2.me/submissions/1743eaa0-4e5c-4775-a401-03824f459866

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselLiftSpecialUnitaryMatrix
import Theorems.hex_16.hex_ad.Thm_GlobalTheory_HenselSU_mul_entries_right
import Theorems.hex_f5.hex_61.Thm_GlobalTheory_HenselSU_mul_entries_left
import Theorems.hex_f6.hex_5d.Thm_GlobalTheory_HenselSU_mul_entries_mul
import Theorems.hex_ac.hex_47.Thm_GlobalTheory_HenselSU_step_herm
import Theorems.hex_4f.hex_b1.Thm_GlobalTheory_HenselSU_herm_cong
import Theorems.hex_2f.hex_f0.Thm_GlobalTheory_HenselSU_smul_top_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.HenselSU
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.HenselSU
theorem _root_.solution (c : R →+* R) (hc : ∀ x, c (c x) = x) (I : Ideal R)
    (hI : ∀ x ∈ I, c x ∈ I) (hcomp : IsAdicComplete I R) (w : R) (hw : w + c w = 1)
    (g : Matrix n n R) (hg : ∀ a b, ((g.map c)ᵀ * g - 1) a b ∈ I) :
    ∃ L : Matrix n n R, (L.map c)ᵀ * L = 1 ∧ ∀ a b, L a b - g a b ∈ I := by
  set Hf : Matrix n n R → Matrix n n R := fun A => (A.map c)ᵀ * A - 1 with hHf
  set seq : ℕ → Matrix n n R := fun k => (fun A => A * (1 - w • Hf A))^[k] g with hseq
  have hseq_succ : ∀ k, seq (k + 1) = seq k * (1 - w • Hf (seq k)) := fun k => by
    simp only [hseq]; rw [Function.iterate_succ_apply']
  have hseq_zero : seq 0 = g := rfl
  have hH : ∀ k a b, Hf (seq k) a b ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro a b; rw [zero_add, pow_one, hseq_zero]; exact hg a b
    | succ k ih =>
      have e := step_herm c hc w hw (seq k)
      rw [← hseq_succ] at e
      have e' : Hf (seq (k + 1)) = (c w * w - 1) • (Hf (seq k) * Hf (seq k))
          + (c w * w) • (Hf (seq k) * Hf (seq k) * Hf (seq k)) := e
      have hHH : ∀ a b, (Hf (seq k) * Hf (seq k)) a b ∈ I ^ (k + 1 + 1) := fun a b =>
        Ideal.pow_le_pow_right (show k + 1 + 1 ≤ (k + 1) + (k + 1) by omega) (by rw [pow_add]; exact mul_entries_mul _ _ ih ih a b)
      intro a b
      rw [e', Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hHH a b))
        (Ideal.mul_mem_left _ _ (mul_entries_left _ _ hHH a b))
  have hdiff : ∀ k a b, seq (k + 1) a b - seq k a b ∈ I ^ (k + 1) := by
    intro k a b
    have : seq (k + 1) a b - seq k a b = -((seq k * (w • Hf (seq k))) a b) := by
      rw [hseq_succ, mul_sub, mul_one, Matrix.sub_apply]; ring
    rw [this]
    exact neg_mem (mul_entries_right _ _ (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ _ (hH k a b)) a b)
  have hcauchy : ∀ a b m k, m ≤ k → seq m a b - seq k a b ∈ I ^ m := by
    intro a b m k hmk
    induction k, hmk using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      have : seq m a b - seq (k + 1) a b = (seq m a b - seq k a b) - (seq (k + 1) a b - seq k a b) := by ring
      rw [this]
      exact Ideal.sub_mem _ ih (Ideal.pow_le_pow_right (by omega) (hdiff k a b))
  have hlim : ∀ a b, ∃ x : R, ∀ k, seq k a b - x ∈ I ^ k := by
    intro a b
    obtain ⟨x, hx⟩ := hcomp.toIsPrecomplete.prec (f := fun k => seq k a b)
      (fun {m k} hmk => by rw [SModEq.sub_mem, smul_top_pow]; exact hcauchy a b m k hmk)
    exact ⟨x, fun k => by have := hx k; rwa [SModEq.sub_mem, smul_top_pow] at this⟩
  choose L hL using hlim
  have hIpow : ∀ k, ∀ x ∈ I ^ k, c x ∈ I ^ k := by
    intro k x hx
    have hle : Ideal.map c I ≤ I := Ideal.map_le_iff_le_comap.mpr fun y hy => hI y hy
    have h1 := Ideal.mem_map_of_mem c hx
    rw [Ideal.map_pow] at h1
    exact Ideal.pow_right_mono hle k h1
  have hzero : ∀ a b, Hf (Matrix.of L) a b = 0 := by
    intro a b
    refine hcomp.toIsHausdorff.haus _ fun k => ?_
    rw [SModEq.sub_mem, sub_zero, smul_top_pow]
    have h1 := herm_cong c (I ^ k) (hIpow k) (Matrix.of L) (seq k) (fun a b => by
      rw [Matrix.of_apply, ← neg_sub]; exact neg_mem (hL a b k)) a b
    have h2 : Hf (seq k) a b ∈ I ^ k := Ideal.pow_le_pow_right (by omega) (hH k a b)
    have : Hf (Matrix.of L) a b = (Hf (Matrix.of L) a b - Hf (seq k) a b) + Hf (seq k) a b := by ring
    rw [this]; exact Ideal.add_mem _ h1 h2
  refine ⟨Matrix.of L, ?_, ?_⟩
  · have : Hf (Matrix.of L) = 0 := by ext a b; exact hzero a b
    exact sub_eq_zero.mp this
  · intro a b
    have h1 := hL a b 1
    have h2 := hdiff 0 a b
    rw [pow_one] at h1
    rw [zero_add, pow_one, hseq_zero] at h2
    have : Matrix.of L a b - g a b = -(seq 1 a b - L a b) + (seq (0 + 1) a b - g a b) := by
      rw [Matrix.of_apply]; ring
    rw [this]; exact Ideal.add_mem _ (neg_mem h1) h2
end GlobalTheory.HenselSU
