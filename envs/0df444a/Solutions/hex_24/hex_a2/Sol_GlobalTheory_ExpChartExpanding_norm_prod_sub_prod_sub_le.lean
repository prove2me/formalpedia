-- Prove2me | solution 1 for GlobalTheory.ExpChartExpanding.norm_prod_sub_prod_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:58:16.071784+00:00
-- url     : https://prove2.me/submissions/9cd977a2-f0c9-4fd8-ab66-8833a16826b7

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Theorems.hex_0c.hex_3f.Thm_GlobalTheory_ExpChartExpanding_norm_exp_smul_sub_one_le
import Theorems.hex_b0.hex_9c.Thm_GlobalTheory_ExpChartExpanding_norm_exp_smul_sub_le
import Theorems.hex_12.hex_e8.Thm_GlobalTheory_ExpChartExpanding_norm_mul_le_left
import Theorems.hex_a7.hex_1d.Thm_GlobalTheory_ExpChartExpanding_norm_mul_le_right
import Theorems.hex_72.hex_8d.Thm_GlobalTheory_ExpChartExpanding_norm_prod_sub_one_le
import Theorems.hex_a8.hex_58.Thm_GlobalTheory_ExpChartExpanding_norm_sum_smul_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
namespace GlobalTheory.ExpChartExpanding
theorem _root_.solution {s : ℝ} : ∀ (m : ℕ) (E : Fin m → A) (t t' : Fin m → ℝ),
    (∀ i, ‖E i‖ ≤ 1) → (∀ i, t i ∈ Set.Icc 0 s) → (∀ i, t' i ∈ Set.Icc 0 s) →
    ‖(List.ofFn fun i => NormedSpace.exp (t i • E i)).prod -
      (List.ofFn fun i => NormedSpace.exp (t' i • E i)).prod - ∑ i, (t i - t' i) • E i‖ ≤
      (∑ i, |t i - t' i|) * (Real.exp (m * s) - 1)
  | 0, E, t, t', _, _, _ => by simp
  | m + 1, E, t, t', hE, ht, ht' => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    have ih := solution m (fun i => E i.succ) (fun i => t i.succ)
      (fun i => t' i.succ) (fun i => hE _) (fun i => ht _) (fun i => ht' _)
    have hP := norm_prod_sub_one_le m (fun i => E i.succ) (fun i => t i.succ)
      (fun i => hE _) (fun i => ht _)
    have hS := norm_sum_smul_le (fun i : Fin m => E i.succ) (fun i => t i.succ - t' i.succ)
      (fun i => hE _)
    have h0 := norm_exp_smul_sub_one_le (hE 0) (ht' 0)
    have h1 := norm_exp_smul_sub_le (hE 0) (ht 0) (ht' 0)
    have hD : ‖(t 0 - t' 0) • E 0‖ ≤ |t 0 - t' 0| := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg (t 0 - t' 0), hE 0]
    have hL : 0 ≤ ∑ i : Fin m, |t i.succ - t' i.succ| := by positivity
    set P := (List.ofFn fun i : Fin m => NormedSpace.exp (t i.succ • E i.succ)).prod
    set P' := (List.ofFn fun i : Fin m => NormedSpace.exp (t' i.succ • E i.succ)).prod
    set x := NormedSpace.exp (t 0 • E 0)
    set x' := NormedSpace.exp (t' 0 • E 0)
    set S := ∑ i : Fin m, (t i.succ - t' i.succ) • E i.succ
    set L := ∑ i : Fin m, |t i.succ - t' i.succ|
    set D := (t 0 - t' 0) • E 0
    have hd := abs_nonneg (t 0 - t' 0)
    set d := |t 0 - t' 0|
    have e : x * P - x' * P' - (D + S) =
        (x - x' - D) * P + D * (P - 1) + x' * (P - P' - S) + (x' - 1) * S := by noncomm_ring
    have h3 : Real.exp (((m + 1 : ℕ) : ℝ) * s) = Real.exp s * Real.exp (m * s) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e, h3]
    have ha := Real.exp_pos s
    have hb := Real.exp_pos (m * s)
    set a := Real.exp s
    set b := Real.exp (m * s)
    have k1 : ‖(x - x' - D) * P‖ ≤ d * (a - 1) * b :=
      (norm_mul_le_right hP).trans (mul_le_mul_of_nonneg_right h1 hb.le)
    have k2 : ‖D * (P - 1)‖ ≤ d * (b - 1) :=
      (norm_mul_le _ _).trans (mul_le_mul hD hP (norm_nonneg _) hd)
    have k3 : ‖x' * (P - P' - S)‖ ≤ a * (L * (b - 1)) :=
      (norm_mul_le_left h0).trans (mul_le_mul_of_nonneg_left ih ha.le)
    have k4 : ‖(x' - 1) * S‖ ≤ (a - 1) * L :=
      (norm_mul_le _ _).trans (mul_le_mul h0 hS (norm_nonneg _) ((norm_nonneg _).trans h0))
    have k5 := norm_add₄_le (a := (x - x' - D) * P) (b := D * (P - 1)) (c := x' * (P - P' - S))
      (d := (x' - 1) * S)
    nlinarith
end GlobalTheory.ExpChartExpanding
