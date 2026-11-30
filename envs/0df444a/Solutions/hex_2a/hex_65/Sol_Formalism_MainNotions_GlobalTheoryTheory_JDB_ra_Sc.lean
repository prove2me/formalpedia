-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.ra_Sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:51:52.22429+00:00
-- url     : https://prove2.me/submissions/ed16a5f2-60fd-4627-bab0-e07151b0f00d

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (S : SizesAt L) (hx : (44 : ℝ) ^ 4 ≤ L.sc.x) :
    0 ≤ L.Sc ∧ L.Sc ≤ L.sc.b' ∧ L.sc.b' ≤ L.sc.b ∧ 100 * L.sc.b ≤ L.sc.a := by

  have hx1 : 1 ≤ L.sc.x := L.sc.one_lt_alt.le
  have hx0 : 0 < L.sc.x := by linarith [L.sc.one_lt_alt]
  have he := L.sc.eps_pos
  have he2 := L.sc.eps_lt
  have hx100 : (100 : ℝ) ≤ L.sc.x := by norm_num at hx; linarith
  have hb0 : 0 < L.sc.b := by simp only [Formalism.BasicNotions.Scale.b]; exact Real.exp_pos _
  have hb'0 : 0 ≤ L.sc.b' := by
    simp only [Formalism.BasicNotions.Scale.b', Formalism.BasicNotions.Scale.a, Formalism.BasicNotions.Scale.X']
    positivity
  have h1 := S.2.1
  simp only [SizeM, szTh] at h1
  have hDel := S.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [SizeDel, szTh] at hDel
  obtain ⟨hD1, -, hD3, hD4, -⟩ := hDel
  have hk5 : (5 : ℝ) ≤ D.R.k := by
    have h2 := D.R.m_add_three_le_k
    have h3 := D.R.two_le_m
    exact_mod_cast (by omega : 5 ≤ D.R.k)
  have hn1 : (1 : ℝ) ≤ D.R.n := by
    have h4 : 1 ≤ D.R.n := by
      show 1 ≤ D.R.ord
      have h2 := D.R.two_le_m
      have h3 := D.R.m_le_f
      omega
    exact_mod_cast h4
  have hScp := L.Sc_pos
  have hw'' : L.sc.w'' D.R.n ≤ L.sc.b' := by
    simp only [Formalism.BasicNotions.Scale.w'']
    exact div_le_self hb'0 (by nlinarith)

  have hkey : L.sc.x ^ (-(L.sc.eps / 100)) * Real.sqrt (L.sc.x * L.sc.delta1)
      = L.sc.x ^ (-(L.sc.eps / 100) + (1 + -(L.sc.eps / 8)) * (1 / 2)) := by
    simp only [Formalism.BasicNotions.Scale.delta1]
    rw [Real.sqrt_eq_rpow, show L.sc.x * L.sc.x ^ (-(L.sc.eps / 8)) = L.sc.x ^ (1 + -(L.sc.eps / 8)) by
      rw [Real.rpow_add hx0, Real.rpow_one], ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
  have hge : L.sc.x ^ ((1 : ℝ) / 4) ≤ L.sc.x ^ (-(L.sc.eps / 100) + (1 + -(L.sc.eps / 8)) * (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hm4 : L.sc.x ^ ((1 : ℝ) / 4) ≤ (D.R.m : ℝ) := by linarith [h1.1]
  have hq0 : 0 < L.sc.x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx0 _
  have hm0 : (0 : ℝ) < D.R.m := lt_of_lt_of_le hq0 hm4
  have hN1 : (1 : ℝ) ≤ (D.R.N D.R.m : ℝ) := by
    have h5 : 1 ≤ D.R.N D.R.m := by
      simp only [Formalism.BasicNotions.Ranks.N]
      have h2 := D.R.m_add_three_le_k
      omega
    exact_mod_cast h5
  have hm10 : (D.R.m : ℝ) ^ 10 ≤ (D.s.Del : ℝ) := by
    have h6 : (0 : ℝ) ≤ (D.R.m : ℝ) ^ 10 := by positivity
    nlinarith
  have hlogm : Real.log ((D.R.m : ℝ) ^ 10) ≤ Real.log (D.s.Del : ℝ) :=
    Real.log_le_log (by positivity) hm10
  rw [Real.log_pow] at hlogm
  have hlm : 1 / 4 * Real.log L.sc.x ≤ Real.log (D.R.m : ℝ) := by
    have h7 := Real.log_le_log hq0 hm4
    rwa [Real.log_rpow hx0] at h7
  have hex : L.sc.x ^ (L.sc.eps / 4) ≤ L.sc.x ^ (L.sc.eps / 3) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hlx : Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 3) := by
    push_cast at hlogm
    nlinarith [Real.log_nonneg hx1]
  have hxe : L.sc.x ≤ Real.exp (L.sc.x ^ (L.sc.eps / 3)) := by
    calc L.sc.x = Real.exp (Real.log L.sc.x) := (Real.exp_log hx0).symm
      _ ≤ Real.exp (L.sc.x ^ (L.sc.eps / 3)) := Real.exp_le_exp.mpr hlx
  refine ⟨hScp.le, ?_, ?_, ?_⟩
  · nlinarith
  · simp only [Formalism.BasicNotions.Scale.b', Formalism.BasicNotions.Scale.a, Formalism.BasicNotions.Scale.X']
    rw [div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right hxe hb0.le]
  · simp only [Formalism.BasicNotions.Scale.a]
    nlinarith [mul_le_mul_of_nonneg_right hx100 hb0.le]
end Formalism.MainNotions.GlobalTheoryTheory.JDB
