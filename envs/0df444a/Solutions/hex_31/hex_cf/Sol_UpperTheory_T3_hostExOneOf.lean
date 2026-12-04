-- Prove2me | solution 1 for UpperTheory.T3.hostExOneOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:06:02.045067+00:00
-- url     : https://prove2.me/submissions/52a7b138-0d1f-4412-ad63-944b7fca4637

import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imports
import Definitions.hex_ce.hex_51.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairHyp
import Definitions.hex_25.hex_fa.Def_Development_AutomorphicArithmetic_MeanSquareBounds_pairEx
import Definitions.hex_d9.hex_ad.Def_Development_AutomorphicArithmetic_CoprimeRanks_AdmChi
import Definitions.hex_7e.hex_d0.Def_Development_AutomorphicArithmetic_CoprimeRanks_FieldAny
import Definitions.hex_7e.hex_e8.Def_Development_AutomorphicArithmetic_ShortNorms_hostExOneOf
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_33.hex_0f.Thm_Formalism_HC_EvenData_exact
import Theorems.hex_bf.hex_b6.Thm_Formalism_HC_EvenGrp_exact
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8e.hex_d5.Thm_Formalism_HC_HostAx_ofRaw_toHostRaw
import Theorems.hex_bc.hex_b4.Thm_Formalism_HC_ModData_exact
import Theorems.hex_f1.hex_bc.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_TuranPowerSumBounds_eps_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_dc.hex_3a.Thm_HostParam_Seam_anyFrame_window
import Theorems.hex_af.hex_7a.Thm_HostParam_Seam_exists_fieldRows_any_ord
import Theorems.hex_3b.hex_29.Thm_QH_pairEx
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
import Theorems.hex_43.hex_4b.Thm_UpperTheory_HF_Formalism_HC_HostRaw_Inert_coprime
import Theorems.hex_a6.hex_75.Thm_UpperTheory_Top_admissibleClassesTwistedChar
import Theorems.hex_72.hex_4d.Thm_UpperTheory_Top_pairHyp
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
attribute [local simp] Formalism.HC.HostAx.ofRaw_toHostRaw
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX UpperTheory.Top HostParam.Seam
namespace UpperTheory.T3
theorem _root_.solution :
    (∀ eps C0 : ℝ, 0 < eps → eps < 1 / 52 → 1 ≤ C0 → ∃ CT2 C8 c6 Cb x0 : ℝ, C0 ≤ C8 ∧ 0 < c6 ∧ 0 < Cb ∧
      ∀ (s : Scale) (R : Ranks) (H0 : HostAx R.toFrame) (M : ℕ) (Y : ℝ), s.eps = eps → x0 ≤ s.x → RankVal s R →
        s.J ≤ C0 → (R.o : ℝ) ≤ C0 → (H0.QS : ℝ) ≤ C0 * R.n → 0 < M → (M : ℝ) ≤ C0 → H0.QS ∣ Nat.lcm (2 ^ (R.e + 2)) M →
        PairWin s Y → PairGood M eps Y s.x H0.q H0.d → FieldRows H0.toHostRaw ⌊Y ^ (eps / 5)⌋₊ → admitted R H0 →
        ∃ (H : Host R) (q0 : ℕ), H.toHostAx = H0 ∧ H.CT2 = CT2 ∧ HostGood s C8 4 c6 Cb H q0 ∧
          R.toFrame.Shares H.TT (s.x ^ (-1 + s.eps))) → GlobalTheory.EX.HostEx := by
  intro h
  refine ⟨2, by norm_num, fun eps h0 h1 => ?_⟩
  obtain ⟨CT2, C8, c6, Cb, x0, hC, hc6, hCb, h⟩ := h eps 4 h0 h1 (by norm_num)
  obtain ⟨Y1, hY1⟩ := QH.pairEx 1 one_pos eps 1 h0 h1 le_rfl
  obtain ⟨x1, hx1⟩ := admissibleClassesTwistedChar eps h0 h1
  obtain ⟨x2, hx2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by positivity : 0 < eps / 5)).eventually_ge_atTop 8)
  refine ⟨CT2, C8, 4, c6, Cb, max (max x0 Y1) (max (max x1 x2) 4), by linarith, by norm_num, hc6, hCb,
    Scales.univ 2 1 le_rfl, fun s hs hx hS => ?_⟩
  have hJ : s.J = 1 := Scales.mem_univ.1 hS
  simp only [max_le_iff] at hx
  obtain ⟨⟨a0, aY⟩, ⟨a1, a2⟩, a4⟩ := hx
  obtain ⟨q, d, hP⟩ := hY1 s.x aY
  rw [Real.rpow_one] at hP
  obtain ⟨hyp, hsp, -⟩ := pairHyp eps s.x q d hP.pair
  have hz := hx2 s.x a2
  have hcard : Nat.card (⊥ : Subgroup (DirichletCharacter ℂ 1)) = 1 := Subgroup.card_bot
  have hW : s.x ≤ s.x ^ (2 + 8 * s.eps) := by
    have := Real.rpow_le_rpow_of_exponent_le s.one_lt_alt.le (show (1 : ℝ) ≤ 2 + 8 * s.eps by linarith [s.eps_pos])
    rwa [Real.rpow_one] at this
  obtain ⟨e, he2, w1, w2⟩ := (anyFrame_window (⊥ : Subgroup (DirichletCharacter ℂ 1))).2.2 2 (s.x ^ (2 + 8 * s.eps))
    (by rw [hcard]; push_cast; linarith)
  have he : 4 * 1 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos he2)
  have hq3 : q ≠ 3 := by
    rintro rfl
    have b1 := hP.pair.q_lo.trans_le (Real.log_le_self (Nat.cast_nonneg _))
    push_cast at b1
    linarith
  obtain ⟨φ, H0, f1, f2, f3, f4, f5, f6, f7, f8, -⟩ :=
    exists_fieldRows_any_ord (⊥ : Subgroup (DirichletCharacter ℂ 1)) (e := e) (b := ⌊s.x ^ (eps / 5)⌋₊) hyp hq3
      hP.coprime he (by rw [hcard, one_pow]; exact Nat.one_le_two_pow) (Nat.le_floor (by push_cast; linarith))
      fun p hp hp2 hpb => hsp p hp hp2 ((Nat.le_floor_iff (by linarith)).1 hpb)
  rw [← f1] at w1 w2
  obtain ⟨R, rfl, hR, hA⟩ := hx1 s φ H0 hs a1 w1 w2
  subst f2 f3 f4
  obtain ⟨H, q0, -, g2, g3, -⟩ := h s R H0 1 s.x hs a0 hR (by rw [hJ]; norm_num)
    (by have : R.o = 1 := f5.trans hcard
        rw [this]; norm_num)
    (by exact_mod_cast f8) one_pos (by norm_num) f7
    ⟨by rw [hJ, div_one, Real.rpow_one], le_rfl⟩ hP f6 hA
  exact ⟨R, H, q0, hR, g2, g3, trivial⟩
end UpperTheory.T3
