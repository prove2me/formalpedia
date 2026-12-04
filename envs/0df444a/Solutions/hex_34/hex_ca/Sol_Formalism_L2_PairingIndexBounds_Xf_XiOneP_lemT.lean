-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.lemT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:23:41.149301+00:00
-- url     : https://prove2.me/submissions/72ad93e1-7214-4e3b-b496-030ec76abb8d

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_f1.hex_3a.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_dvd_of_normC
import Theorems.hex_e9.hex_dd.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_norm_max
import Theorems.hex_28.hex_42.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_tr_int
import Theorems.hex_ec.hex_ba.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_nm_int
import Theorems.hex_71.hex_1a.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_Lp_int
import Theorems.hex_85.hex_af.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_pzpow_le
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime]
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (z : 𝓞 D.host.K) {k m : ℕ} (hkm : k ≤ m)
    (h1 : ‖Lp D lam (oE D z)‖ ≤ (p : ℝ) ^ (-(m : ℤ)))
    (h2 : ‖Lp D lam (D.host.conj (oE D z))‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    ∃ u : 𝓞 D.host.K, oE D z = (p : D.host.E) ^ k * oE D u := by
  obtain ⟨t, ht⟩ := tr_int D z
  obtain ⟨n, hn⟩ := nm_int D z
  have hpm := pzpow_le (p := p) hkm
  have hpos : (0 : ℝ) ≤ (p : ℝ) ^ (-(m : ℤ)) := by positivity
  have htd : ((p ^ k : ℕ) : ℤ) ∣ t := by
    have : ‖(t : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      rw [← Lp_int D lam, ← ht, map_add]
      exact (norm_max _ _).trans (max_le (h1.trans hpm) (h2.trans hpm))
    have := dvd_of_normC this
    exact_mod_cast this
  have hnd : ((p ^ (2 * k) : ℕ) : ℤ) ∣ n := by
    have : ‖(n : ℂ_[p])‖ ≤ (p : ℝ) ^ (-((2 * k : ℕ) : ℤ)) := by
      rw [← Lp_int D lam, ← hn, map_mul, norm_mul]
      have e : (p : ℝ) ^ (-((2 * k : ℕ) : ℤ)) = (p : ℝ) ^ (-(k : ℤ)) * (p : ℝ) ^ (-(k : ℤ)) := by
        rw [← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]; congr 1; push_cast; ring
      rw [e]
      exact mul_le_mul (h1.trans hpm) (h2.trans hpm) (norm_nonneg _) (by positivity)
    have := dvd_of_normC this
    exact_mod_cast this
  obtain ⟨t', rfl⟩ := htd
  obtain ⟨n', rfl⟩ := hnd
  have hp0 : (p : D.host.K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set w : D.host.K := (z : D.host.K) / (p : D.host.K) ^ k with hw
  have hrelE : oE D z ^ 2 - (((p ^ k : ℕ) : ℤ) * t' : ℤ) * oE D z + (((p ^ (2 * k) : ℕ) : ℤ) * n' : ℤ) = 0 := by
    rw [← ht, ← hn]; ring
  have hrelK : w ^ 2 - (t' : D.host.K) * w + (n' : D.host.K) = 0 := by
    have hzw : (z : D.host.K) = (p : D.host.K) ^ k * w := by rw [hw]; field_simp
    have hrelK0 : (z : D.host.K) ^ 2 - (((p ^ k : ℕ) : ℤ) * t' : ℤ) * (z : D.host.K) +
        (((p ^ (2 * k) : ℕ) : ℤ) * n' : ℤ) = 0 := by
      apply (algebraMap D.host.K D.host.E).injective
      simpa using hrelE
    rw [hzw] at hrelK0
    have hpk : ((p : D.host.K) ^ k) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp0)
    apply (mul_right_inj' hpk).mp
    rw [mul_zero, ← hrelK0]
    push_cast; ring
  have hwi : IsIntegral ℤ w := by
    refine ⟨Polynomial.X ^ 2 + (Polynomial.C (-t') * Polynomial.X + Polynomial.C n'), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_add (Polynomial.degree_linear_lt)
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul,
        Polynomial.eval₂_C]
      rw [← hrelK]; simp; ring
  refine ⟨⟨w, hwi⟩, ?_⟩
  show oE D z = (p : D.host.E) ^ k * ((w : D.host.K) : D.host.E)
  rw [hw]
  have hp0E : (p : D.host.E) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  push_cast
  field_simp
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
