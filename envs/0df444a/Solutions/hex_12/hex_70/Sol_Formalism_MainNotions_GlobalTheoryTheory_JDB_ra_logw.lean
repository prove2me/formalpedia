-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.ra_logw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:00:31.176317+00:00
-- url     : https://prove2.me/submissions/b390a5f2-6ae6-4572-af18-1bf991906c58

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Theorems.hex_79.hex_14.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_ra_w_eq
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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L)
    (hy : 4 * (1 + 9 / L.sc.eps) ≤ L.sc.x ^ (L.sc.eps / 3)) :
    3 / 4 * L.sc.L ≤ Real.log (L.sc.w'' D.R.n) := by

  have hx1 : 1 ≤ L.sc.x := L.sc.one_lt_alt.le
  have hx0 : 0 < L.sc.x := by linarith [L.sc.one_lt_alt]
  have he := L.sc.eps_pos
  have he2 := L.sc.eps_lt
  have hw := ra_w_eq L
  have hN := S.1
  simp only [SizeN, szTh] at hN
  have hn0 : (0 : ℝ) < D.R.n := by
    have h1 : 0 < D.R.n := by
      show 0 < D.R.ord
      have h2 := D.R.two_le_m
      have h3 := D.R.m_le_f
      omega
    exact_mod_cast h1
  have hlogn : Real.log (D.R.n : ℝ) ≤ (2 + 8 * L.sc.eps + L.sc.eps / 100) * Real.log L.sc.x := by
    have h4 := Real.log_le_log hn0 hN.2
    rwa [Real.log_rpow hx0] at h4
  have hlx : 0 ≤ Real.log L.sc.x := Real.log_nonneg hx1
  obtain ⟨y, hyd⟩ : ∃ y, y = L.sc.x ^ (L.sc.eps / 3) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hyd]; exact Real.rpow_pos_of_pos hx0 _
  have hly : Real.log y = L.sc.eps / 3 * Real.log L.sc.x := by rw [hyd, Real.log_rpow hx0]
  have hly2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
  have hL3 : L.sc.L = y ^ 3 := by
    rw [hyd, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    show L.sc.x ^ L.sc.eps = _
    congr 1
    push_cast
    ring
  rw [← hyd] at hy hw
  have hey : 4 * L.sc.eps + 36 ≤ L.sc.eps * y := by
    have h5 : 4 * (1 + 9 / L.sc.eps) * L.sc.eps = 4 * L.sc.eps + 36 := by
      field_simp
      ring
    nlinarith
  have hy4 : 4 ≤ y := by
    have : 0 ≤ 9 / L.sc.eps := by positivity
    linarith
  have hel : L.sc.eps * Real.log L.sc.x ≤ 3 * y := by nlinarith
  have hen : L.sc.eps * Real.log (D.R.n : ℝ) ≤ 7 * y := by
    have h6 : L.sc.eps * Real.log (D.R.n : ℝ)
        ≤ (2 + 8 * L.sc.eps + L.sc.eps / 100) * (L.sc.eps * Real.log L.sc.x) := by
      nlinarith [mul_le_mul_of_nonneg_left hlogn he.le]
    have h7 : (2 + 8 * L.sc.eps + L.sc.eps / 100) * (L.sc.eps * Real.log L.sc.x)
        ≤ (2 + 8 * L.sc.eps + L.sc.eps / 100) * (3 * y) :=
      mul_le_mul_of_nonneg_left hel (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right (show 2 + 8 * L.sc.eps + L.sc.eps / 100 ≤ (7 : ℝ) / 3 by linarith) hy0.le]
  have h8 : 36 * y ^ 2 ≤ L.sc.eps * y * y ^ 2 := by nlinarith [sq_nonneg y]
  have hgoal : L.sc.eps * (Real.log (D.R.n : ℝ) + y) ≤ L.sc.eps * (y ^ 3 / 4) := by
    nlinarith [mul_le_mul_of_nonneg_right he2.le hy0.le, mul_le_mul_of_nonneg_right hy4 hy0.le]
  have h9 : Real.log (D.R.n : ℝ) + y ≤ y ^ 3 / 4 := le_of_mul_le_mul_left hgoal he
  rw [hw, hL3]
  nlinarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
