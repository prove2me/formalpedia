-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:28:29.61596+00:00
-- url     : https://prove2.me/submissions/7cf175a6-3209-4e5c-8b9f-336479e69f38

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_a7.hex_f9.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_fK_cjK
import Theorems.hex_5a.hex_14.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_idem_norm
import Theorems.hex_58.hex_5d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_idem_all
import Theorems.hex_e9.hex_ea.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_ip
import Theorems.hex_f6.hex_f0.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ip_bd
import Theorems.hex_7c.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_pz_pos
import Theorems.hex_ff.hex_2e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mono
import Theorems.hex_36.hex_34.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mul
import Theorems.hex_18.hex_cd.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_cj
import Theorems.hex_c4.hex_94.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_sum
import Theorems.hex_bd.hex_54.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_ppow
import Theorems.hex_53.hex_d0.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_ppow_inv
import Theorems.hex_86.hex_59.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_idem
import Theorems.hex_e0.hex_3c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_smul
import Theorems.hex_65.hex_02.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_change
import Theorems.hex_69.hex_84.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_coord
import Theorems.hex_b8.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_memOf
import Theorems.hex_34.hex_9f.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_ipOf
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_8f.hex_87.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_conj_O
import Theorems.hex_d5.hex_59.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_conj_conj
import Theorems.hex_bf.hex_a1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_p_pow
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {r : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution {A B : AddSubgroup (VC D N N')} {f g : Fin r → Matrix (Fin N') (Fin N) D.host.E}
    (hA : LB D cc δ p A f) (hB : LB D cc δ p B g) {m0 : ℕ} (hm0 : 1 ≤ m0) {ε : 𝓞 D.host.K}
    (hId : IsIdem D lam m0 ε) {Np : ℕ} (hcom : ∀ v ∈ B, ((p : ℂ) ^ Np) • v ∈ A)
    {c d : Fin r → Fin r → D.host.K} (hc : ∀ j, ee D cc δ g j = cv D cc δ f (fun i => c i j))
    (hd : ∀ i, ee D cc δ f i = cv D cc δ g (fun j => d j i)) (t : ℕ)
    (hbd : ∀ i j, ‖tKc D lam (c i j)‖ ≤ (p : ℝ) ^ (t : ℤ)) (i j : Fin r) :
    ‖tK D lam (d j i)‖ ≤ (p : ℝ) ^ (t : ℤ) := by
  have hp0K : (p : D.host.K) ^ Np ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hc1 : ∀ i j, Bd D lam (c i j) Np t := by
    intro i j
    have hmem : cv D cc δ f (fun i => (p : D.host.K) ^ Np * c i j) ∈ A := by
      rw [cv_smul, ← hc, map_pow, map_natCast]; exact hcom _ (hB.mem j)
    have h2 := (Bd.ppow_inv (D := D) (lam := lam) Np).mul (hA.ipOf lam hmem i).bd
    refine ⟨?_, hbd i j⟩
    have e : ((p : D.host.K) ^ Np)⁻¹ * ((p : D.host.K) ^ Np * c i j) = c i j := by field_simp
    rw [e] at h2
    simpa using h2.1
  obtain ⟨η, hη⟩ := idem_all D lam hm0 hId Np
  obtain ⟨η', hη'⟩ := conj_O D η
  have hηK : (η' : D.host.K) = cjK D (η : D.host.K) := Subtype.ext hη'
  have hbη := Bd.idem (m := m0 + Np) (by omega) hη
  have hbη' : Bd D lam (η' : D.host.K) (-((m0 + Np : ℕ) : ℤ)) 0 := hηK ▸ hbη.cj
  have hκ : (((p : 𝓞 D.host.K) ^ t * η : 𝓞 D.host.K) : D.host.K) = (p : D.host.K) ^ t * (η : D.host.K) := by
    push_cast; rfl
  have hκ' : (((p : 𝓞 D.host.K) ^ t * η' : 𝓞 D.host.K) : D.host.K) = (p : D.host.K) ^ t * (η' : D.host.K) := by
    push_cast; rfl
  have hx : fK D ((p : D.host.K) ^ t * (η : D.host.K)) • ee D cc δ f i ∈ B := by
    apply hB.sd
    intro v hv
    obtain ⟨ζ, hvζ, hζ⟩ := hB.coord lam hv
    have e1 : Hf D (tor0 D cc δ) (fK D ((p : D.host.K) ^ t * (η : D.host.K)) • ee D cc δ f i) v =
        Hf D (tor0 D cc δ) (ee D cc δ f i) (fK D ((p : D.host.K) ^ t * (η' : D.host.K)) • v) := by
      rw [Hf_smul_left, Hf_smul_right]
      congr 1
      rw [hηK, map_mul, map_mul, map_mul, fK_cjK, Complex.conj_conj, map_pow, map_pow, map_natCast,
        Complex.conj_natCast]
    rw [e1]
    apply hA.int _ (hA.mem i)
    have e2 : fK D ((p : D.host.K) ^ t * (η' : D.host.K)) • v =
        cv D cc δ f (fun i' => ((p : D.host.K) ^ t * (η' : D.host.K)) * ∑ j', c i' j' * ζ j') := by
      rw [cv_smul, ← cv_change hc, ← hvζ]
    rw [e2]
    apply hA.memOf lam (Np := Np)
    · intro i'
      have h3 : Bd D lam (∑ j', c i' j' * ζ j') (Np + 0) (t + 0) :=
        Bd.sum _ fun j' _ => (hc1 i' j').mul (hζ j').bd
      exact ((((Bd.ppow t).mul hbη').mul h3).mono (by push_cast; omega) (by omega)).ip
    · rw [← e2, smul_comm, ← hκ']
      exact hA.ok _ _ (hcom _ hv)
  rw [hd, ← cv_smul] at hx
  have h4 := (hB.ipOf lam hx j).1
  obtain ⟨-, h5, -⟩ := idem_norm D lam (m := m0 + Np) (by omega) hη
  rw [map_mul, map_mul, norm_mul, norm_mul, h5, mul_one, map_pow, map_natCast, normC_p_pow] at h4
  have hpos := pz_pos (p := p) (t : ℤ)
  calc ‖tK D lam (d j i)‖ = (p : ℝ) ^ (t : ℤ) * ((p : ℝ) ^ (-(t : ℤ)) * ‖tK D lam (d j i)‖) := by
        rw [← mul_assoc, ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]; simp
    _ ≤ (p : ℝ) ^ (t : ℤ) * 1 := mul_le_mul_of_nonneg_left h4 hpos.le
    _ = _ := mul_one _
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
