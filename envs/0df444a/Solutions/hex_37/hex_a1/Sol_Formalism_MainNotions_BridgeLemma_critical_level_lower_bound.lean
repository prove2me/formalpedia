-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.critical_level_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:30.371168+00:00
-- url     : https://prove2.me/submissions/160f505e-aab4-482b-9d55-342305fc6ef8

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Theorems.hex_09.hex_9c.Thm_Formalism_MainNotions_BridgeLemma_v_ge_of_hyp
import Theorems.hex_9a.hex_f2.Thm_Formalism_MainNotions_BridgeLemma_ka_pos_of
import Theorems.hex_92.hex_bc.Thm_Formalism_MainNotions_BridgeLemma_gg_pos
import Theorems.hex_5c.hex_97.Thm_Formalism_MainNotions_BridgeLemma_VV_pos
import Theorems.hex_95.hex_b5.Thm_Formalism_MainNotions_BridgeLemma_last_shifted_parameter_eq
import Theorems.hex_73.hex_e1.Thm_Formalism_MainNotions_BridgeLemma_cfg_aeff
import Theorems.hex_d6.hex_9e.Thm_Formalism_MainNotions_BridgeLemma_cfg_aeff_pos
import Theorems.hex_da.hex_10.Thm_Formalism_MainNotions_BridgeLemma_cOne_ge
import Theorems.hex_1e.hex_a4.Thm_Formalism_FourierDecayAlt_P_critical_threshold_lower_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e8.hex_74.Thm_Formalism_MainNotions_BridgeLemma_Tcrit_eq
import Theorems.hex_04.hex_43.Thm_Formalism_MainNotions_BridgeLemma_Vand_lam
import Theorems.hex_5e.hex_ea.Thm_Formalism_MainNotions_BridgeLemma_Vand_u
import Theorems.hex_93.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_cfg_ok
import Theorems.hex_e3.hex_d3.Thm_Formalism_MainNotions_BridgeLemma_cfg_small
import Theorems.hex_8d.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_isWord_deOf
import Theorems.hex_dc.hex_31.Thm_Formalism_MainNotions_BridgeLemma_m_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT ep0 CV C3' : ℝ} (h40 : 40 ≤ Cl)
    (hep : ep0 ≤ 1 / 2) (hC3 : 1 ≤ C3') : LocalBesselAndTopKernel.LocalTiedPairs D large₂ C0 C' Cl Cg cb Cu cT CT ep0 CV C3' := by
  rintro ⟨hD, hH, -⟩ hG u τ
  have ok := cfg_ok hD hH τ
  have sm := cfg_small hH h40 τ
  have hv1 := v_ge_of_hyp hH
  have hka := ka_pos_of hv1
  have hH' := hH
  dsimp only [StandingHypotheses] at hH'
  obtain ⟨-, -, hmf, hfk, -, -, -, -, -, -, -, hg1, -, -, -, hbO, -, -, -, -, -, -, -, -, -⟩ := hH'
  have hm2 : 2 ≤ D.R.m := ok.hm
  have hk16n : 16 ≤ D.R.k :=
    le_trans (le_trans (by norm_num) (Nat.pow_le_pow_left hm2 4)) (hmf.trans hfk)
  have hk16 : (16 : ℝ) ≤ D.R.k := by exact_mod_cast hk16n
  have hb1 : 1 ≤ large₂.sc.b := sm.hbb
  have hrd1 : 1 ≤ D.host.rdE := by
    have hvdef : D.host.v = D.host.rdE / 2 := rfl
    linarith
  have hka_eq : D.host.ka = 2 * Real.pi / D.host.rdE := by
    show Real.pi / D.host.v = _
    rw [show D.host.v = D.host.rdE / 2 from rfl]
    field_simp
  have hg0 : (16 : ℝ) ^ 8 ≤ (D.host.g 0 : ℝ) := by
    have h16 : (16 : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := by nlinarith
    exact le_trans (pow_le_pow_left₀ (by norm_num) h16 8) hg1
  have hg1' : (1 : ℝ) ≤ (D.host.g 1 : ℝ) := by exact_mod_cast (D.host.g_prime 1).one_lt.le
  have hgg : 2 * Real.pi ≤ gg D := by
    unfold gg
    nlinarith [Real.pi_le_four]
  obtain ⟨hG1, hG2⟩ := hG τ
  have hVVpos := VV_pos D τ
  have hvpos : 0 < vand (lamSH D.R (D.hc τ)) := by
    by_contra hneg
    push_neg at hneg
    have h3 : Real.exp (CV * D.R.k * D.R.m * large₂.sc.L) * vand (lamSH D.R (D.hc τ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg
    linarith
  have hFD : Sz.FormalDegreeLower (cfgOf D τ) (1 / 2) (VV D τ) := by
    unfold Sz.FormalDegreeLower
    rw [Vand_lam D τ]
    nlinarith
  have hTL := Formalism.FourierDecayAlt.P.critical_threshold_lower_bound (cfgOf D τ) D.R.rS large₂.sc.b (deOf D u) D.host.ka D.host.rdE
    (gg D) (VV D τ) ok (m_eq D) sm (isWord_deOf D u) hrd1 hka_eq hgg hFD
  rw [← Tcrit_eq D u τ hka.le, ← Vand_u D u τ (last_shifted_parameter_eq hD u τ), ← cfg_aeff D u τ]
  refine le_trans ?_ hTL
  show _ ≤ Sz.cOne (cfgOf D τ) large₂.sc.b * gg D ^ D.R.m * (D.host.ka ^ (D.R.m - 1))⁻¹ *
    (∏ j ∈ Finset.Icc 1 D.R.m, bOne D τ j) / (cfgOf D τ).aeff
  have hpow : D.host.ka ^ (-((D.R.m : ℝ) - 1)) = (D.host.ka ^ (D.R.m - 1))⁻¹ := by
    rw [Real.rpow_neg hka.le, show ((D.R.m : ℝ) - 1) = ((D.R.m - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ D.R.m)]
      simp, Real.rpow_natCast]
  rw [hpow]
  have hkC : (D.R.k : ℝ) ^ (-C3') ≤ 1 / 5 := by
    have h1 : (D.R.k : ℝ) ^ (-C3') ≤ (D.R.k : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : (D.R.k : ℝ)⁻¹ ≤ (16 : ℝ)⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).2 hk16
    linarith
  have hc1 := cOne_ge ok sm
  have hP : 0 ≤ ∏ j ∈ Finset.Icc 1 D.R.m, bOne D τ j := by
    refine Finset.prod_nonneg fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    exact le_trans (le_max_of_le_left (Real.rpow_nonneg (by linarith) _)) (hbO τ j h1 h2).1
  have hA : 0 ≤ gg D ^ D.R.m * (D.host.ka ^ (D.R.m - 1))⁻¹ * (∏ j ∈ Finset.Icc 1 D.R.m, bOne D τ j)
      / (cfgOf D τ).aeff := by
    have h1 := cfg_aeff_pos ok
    have h2 := gg_pos D
    positivity
  have key := mul_le_mul_of_nonneg_right (hkC.trans hc1) hA
  exact (le_of_eq (by ring)).trans (key.trans (le_of_eq (by ring)))
end Formalism.MainNotions.BridgeLemma
