-- Prove2me | solution 1 for GlobalTheory.OtherLoss.eatX_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:42:34.937955+00:00
-- url     : https://prove2.me/submissions/6233a00d-8cbc-4c06-b1ae-0479e303c86c

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_b4.hex_9a.Def_Development_AutomorphicArithmetic_OrbitLabellings_TwoPowDvdSubOrAddOneOfOddAddOrderOfHP
import Definitions.hex_9a.hex_d0.Def_Development_AutomorphicArithmetic_OrbitLabellings_SumLogDivCubeLeOfTwoPowDvd
import Definitions.hex_75.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OtherLossSum
import Theorems.hex_22.hex_00.Thm_GlobalTheory_OtherLoss_nums
import Theorems.hex_3c.hex_3b.Thm_GlobalTheory_OtherLoss_wPl_bounds
import Theorems.hex_41.hex_f1.Thm_GlobalTheory_OtherLoss_card_le_f
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.OtherLoss
open Formalism.MainNotions.G
namespace GlobalTheory.OtherLoss
theorem _root_.solution {D : D7} {L : SizeData₂ D} (h : SizesAt L) {c : ErrC}
    (h3 : c.c6 = 12) {j : ℕ} (hj : j ∈ SizeData₂.lifts D) {p : ℕ} (hp : 2 ≤ p) :
    |EatX L c j p| * Real.log p ≤
      9 * (D.R.f * L.sc.b) * (D.R.k * if IsCs D p then Real.log p / (p : ℝ) ^ 3 else 0) +
        24 * (D.R.f * L.etaSz * L.sc.L) := by
  obtain ⟨-, -, -, -, hN2, -, -, -, h2x, -⟩ := nums h
  have hx1 := L.sc.one_lt_alt
  have hb : 0 < L.sc.b := Real.exp_pos _
  have hL : 1 ≤ L.sc.L := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
  have hη := L.etaSz_pos
  have hkn := D.R.m_add_three_le_k
  have hk : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hl0 : 0 < Real.log p := Real.log_pos (by linarith)
  have hlogb : Real.log L.sc.b = L.sc.L := Real.log_exp _
  have ha1 : 1 ≤ L.sc.a := one_le_mul_of_one_le_of_one_le hx1.le (by linarith)
  have ha2 : L.sc.a ≤ L.sc.b ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2x hb.le
    unfold Scale.a at ha1 ⊢
    linarith only [this, ha1]
  have la0 : 0 ≤ Real.log L.sc.a := Real.log_nonneg ha1
  have la1 : Real.log L.sc.a ≤ 2 * L.sc.L := by
    have := Real.log_le_log (by linarith) ha2
    rw [Real.log_pow, hlogb] at this
    exact_mod_cast this
  unfold EatX
  split_ifs with hc
  swap
  · simp only [abs_zero, zero_mul, mul_zero, zero_add]
    positivity
  have s0 : 0 ≤ ∑ z ∈ kindBC D p, wPl D j z := Finset.sum_nonneg fun z _ => (wPl_bounds h hj z).1
  have s1 : ∑ z ∈ kindBC D p, wPl D j z ≤ 9 * (D.R.f * L.sc.b) := by
    have a := Finset.sum_le_card_nsmul _ _ _ (fun z (_ : z ∈ kindBC D p) => (wPl_bounds h hj z).2.1)
    rw [nsmul_eq_mul] at a
    have a2 := mul_le_mul_of_nonneg_right (card_le_f D (kindBC D p)) (by positivity : 0 ≤ 9 * L.sc.b)
    linarith
  have hk1 : (0 : ℝ) ≤ D.R.k - 1 := by linarith
  have lb : 0 ≤ Real.logb p L.sc.a := div_nonneg la0 hl0.le
  rw [h3, abs_of_nonneg (by positivity), add_mul]
  refine add_le_add ?_ ?_
  · have a : ((D.R.k : ℝ) - 1) * ∑ z ∈ kindBC D p, wPl D j z ≤ D.R.k * (9 * (D.R.f * L.sc.b)) :=
      mul_le_mul (by linarith) s1 s0 (by linarith)
    calc _ = (((D.R.k : ℝ) - 1) * ∑ z ∈ kindBC D p, wPl D j z) * (Real.log p / (p : ℝ) ^ 3) := by ring
      _ ≤ D.R.k * (9 * (D.R.f * L.sc.b)) * (Real.log p / (p : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right a (by positivity)
      _ = _ := by ring
  · have e : 12 * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a * Real.log p =
        12 * (D.R.f * (Nm D ^ 2 * Real.log L.sc.a)) := by
      unfold Real.logb
      field_simp
    rw [e]
    have a : Nm D ^ 2 * Real.log L.sc.a ≤ L.etaSz * (2 * L.sc.L) := mul_le_mul hN2 la1 la0 hη.le
    have a2 := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ D.R.f)
    linarith
end GlobalTheory.OtherLoss
