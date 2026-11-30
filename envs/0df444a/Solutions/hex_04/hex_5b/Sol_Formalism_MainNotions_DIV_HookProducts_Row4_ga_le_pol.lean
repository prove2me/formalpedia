-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.Row4.ga_le_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:26.675949+00:00
-- url     : https://prove2.me/submissions/6b475bc6-5d0e-4add-81b8-719a80198eba

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
import Theorems.hex_99.hex_c5.Thm_Formalism_MainNotions_DIV_HookProducts_Row4_ga_le_at
import Theorems.hex_02.hex_4d.Thm_Formalism_MainNotions_DIV_HookProducts_Row4_logX_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.Row4
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
open Formalism.MainNotions.DIV.Proofs.HHParts
namespace Formalism.MainNotions.DIV.HookProducts.Row4
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg)
    (hF : ∀ w, ParametersFill X K w) (hM : Formalism.MainNotions.CornerGLContinuity.MertensBound D) (hS : SizesAt L) :
    L.Ga ≤ 64 * Formalism.MainNotions.DIV.Proofs.szPol L ^ 4 * L.sc.b := by
  have hga := ga_le_at P X K hK hF hM
  have hlog := logX_le hS.1 hS.2.2.1
  have hN' : SizeN L := hS.1
  have hK' : SizeK L := hS.2.2.1
  have hTTs : Formalism.MainNotions.SizeTT L := hS.2.2.2.2.2.2.2.1
  obtain ⟨-, hn2⟩ := hN'
  obtain ⟨hk1, -⟩ := hK'
  obtain ⟨-, hTT⟩ := hTTs
  have hx1 := L.sc.one_lt_alt
  have he := L.sc.eps_pos
  have hx0 : 0 < L.sc.x := lt_trans zero_lt_one hx1
  have hb : 0 < L.sc.b := by
    simp only [Scale.b]
    exact Real.exp_pos _
  have hδ : L.sc.delta1 ≤ 1 := by
    simp only [Scale.delta1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)
  have hn0 : (0 : ℝ) ≤ (D.R.n : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ (D.R.k : ℝ) := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ (D.host.TT.card : ℝ) := Nat.cast_nonneg _
  have hTT' : (D.host.TT.card : ℝ) ≤ 2 * D.R.n := by
    simp only [Formalism.MainNotions.szNst] at hTT
    have q := mul_le_mul_of_nonneg_left hδ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn0)
    linarith
  have hnx : (D.R.n : ℝ) * L.sc.x ≤ D.R.k := by
    have q1 : L.sc.x ^ (2 + 8 * L.sc.eps + Formalism.MainNotions.szTh L) * L.sc.x =
        L.sc.x ^ (2 + 8 * L.sc.eps + Formalism.MainNotions.szTh L + 1) := (Real.rpow_add_one hx0.ne' _).symm
    have q2 : L.sc.x ^ (2 + 8 * L.sc.eps + Formalism.MainNotions.szTh L + 1) ≤
        L.sc.x ^ (9 / 2 + 10 * L.sc.eps - Formalism.MainNotions.szTh L) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by simp only [Formalism.MainNotions.szTh]; linarith)
    have q3 := mul_le_mul_of_nonneg_right hn2 hx0.le
    linarith
  have hL0 : 0 ≤ L.sc.L := by
    simp only [Scale.L]
    exact Real.rpow_nonneg hx0.le _
  have hf : (0 : ℝ) ≤ (D.R.f : ℝ) := by positivity
  have ht : (0 : ℝ) ≤ (D.R.t : ℝ) := by positivity
  have hNm : (0 : ℝ) ≤ (D.R.N D.R.m : ℝ) := by positivity
  have hmk : (D.R.m : ℝ) + D.R.k ≤ Formalism.MainNotions.DIV.Proofs.szPol L := by
    unfold Formalism.MainNotions.DIV.Proofs.szPol; linarith
  have hQ1 : 1 ≤ Formalism.MainNotions.DIV.Proofs.szPol L := by
    unfold Formalism.MainNotions.DIV.Proofs.szPol; linarith
  have hQ0 : 0 ≤ Formalism.MainNotions.DIV.Proofs.szPol L := by linarith
  have e1 : (D.host.TT.card : ℝ) * L.sc.x ≤ 2 * D.R.k := by
    have q := mul_le_mul_of_nonneg_right hTT' hx0.le
    linarith
  have e2 : (D.R.m : ℝ) * ((D.host.TT.card : ℝ) * L.sc.x) ≤ (D.R.m : ℝ) * (2 * D.R.k) :=
    mul_le_mul_of_nonneg_left e1 hm0
  have e3 : ((D.R.m : ℝ) + D.R.k) * ((D.R.m : ℝ) + D.R.k) ≤
      Formalism.MainNotions.DIV.Proofs.szPol L * Formalism.MainNotions.DIV.Proofs.szPol L :=
    mul_self_le_mul_self (by linarith) hmk
  have hA : (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ≤ Formalism.MainNotions.DIV.Proofs.szPol L ^ 2 := by
    linarith [sq_nonneg ((D.R.m : ℝ) - D.R.k), mul_self_nonneg (Formalism.MainNotions.DIV.Proofs.szPol L)]
  have hA0 : 0 ≤ (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x :=
    mul_nonneg (mul_nonneg hm0 hT0) hx0.le
  have ha : L.sc.a = L.sc.x * L.sc.b := rfl
  rw [ha] at hga
  have s1 : L.Ga ≤ 16 * L.sc.b * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x) *
      Real.log (L.sc.X'' D.R.n + 1) := by linarith
  have s2 : 16 * L.sc.b * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x) *
      Real.log (L.sc.X'' D.R.n + 1) ≤
      16 * L.sc.b * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x) *
      (4 * Formalism.MainNotions.DIV.Proofs.szPol L) :=
    mul_le_mul_of_nonneg_left hlog (mul_nonneg (mul_nonneg (by norm_num) hb.le) hA0)
  have s3 : 16 * L.sc.b * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x) *
      (4 * Formalism.MainNotions.DIV.Proofs.szPol L) ≤
      16 * L.sc.b * Formalism.MainNotions.DIV.Proofs.szPol L ^ 2 * (4 * Formalism.MainNotions.DIV.Proofs.szPol L) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) hb.le)) (by linarith)
  have s4 : Formalism.MainNotions.DIV.Proofs.szPol L ^ 3 ≤ Formalism.MainNotions.DIV.Proofs.szPol L ^ 4 :=
    pow_le_pow_right₀ hQ1 (by norm_num)
  have s5 : 64 * Formalism.MainNotions.DIV.Proofs.szPol L ^ 3 * L.sc.b ≤ 64 * Formalism.MainNotions.DIV.Proofs.szPol L ^ 4 * L.sc.b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s4 (by norm_num)) hb.le
  linarith [s1, s2, s3, s5]
end Formalism.MainNotions.DIV.HookProducts.Row4
