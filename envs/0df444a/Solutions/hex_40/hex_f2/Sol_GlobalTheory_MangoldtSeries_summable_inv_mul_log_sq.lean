-- Prove2me | solution 1 for GlobalTheory.MangoldtSeries.summable_inv_mul_log_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:37:16.216723+00:00
-- url     : https://prove2.me/submissions/eb718937-f0be-43b2-8d6b-ffd37fdb541b

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0ZeroFreeRegionBoundStatement
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogDerivSeriesOfExplicit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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


section
open Finset ArithmeticFunction Filter Topology
noncomputable section
namespace GlobalTheory.MangoldtSeries
private lemma sum_Ico_sub_succ_eq_telescope (n : ℕ) :
    1 / (((n + 3 : ℕ) : ℝ) * Real.log ((n + 3 : ℕ) : ℝ) ^ 2) ≤
      1 / Real.log ((n + 2 : ℕ) : ℝ) - 1 / Real.log ((n + 3 : ℕ) : ℝ) := by
  push_cast
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have ha : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have hab : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have hb : 0 < Real.log ((n : ℝ) + 3) := by linarith
  have hd : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 3) ≤ -1 / ((n : ℝ) + 3) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 2) / ((n : ℝ) + 3) by positivity)
    have e : ((n : ℝ) + 2) / ((n : ℝ) + 3) - 1 = -1 / ((n : ℝ) + 3) := by field_simp; ring
    linarith
  have h : 1 ≤ (Real.log ((n : ℝ) + 3) - Real.log ((n : ℝ) + 2)) * ((n : ℝ) + 3) := by
    have := mul_le_mul_of_nonneg_right hd (show (0 : ℝ) ≤ (n : ℝ) + 3 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log ((n : ℝ) + 3))),
    mul_le_mul_of_nonneg_right hab hb.le]
end GlobalTheory.MangoldtSeries
end
end

set_option autoImplicit false
open Finset ArithmeticFunction Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.MangoldtSeries
namespace GlobalTheory.MangoldtSeries
theorem _root_.solution :
    Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.log n ^ 2)) := by
  set f := fun n : ℕ => 1 / ((n : ℝ) * Real.log n ^ 2) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [hf]; positivity
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 3), f i ≤
      f 2 + 1 / Real.log 2 - 1 / Real.log ((n + 2 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => norm_num [Finset.sum_range_succ, hf]
    | succ n ih =>
      rw [show n + 1 + 3 = (n + 3) + 1 from rfl, Finset.sum_range_succ,
        show n + 1 + 2 = n + 3 from rfl]
      have ht : f (n + 3) ≤ 1 / Real.log ((n + 2 : ℕ) : ℝ) - 1 / Real.log ((n + 3 : ℕ) : ℝ) :=
        sum_Ico_sub_succ_eq_telescope n
      linarith
  refine summable_of_sum_range_le hf0 (c := f 2 + 1 / Real.log 2) (fun m => ?_)
  have hlog : 0 ≤ 1 / Real.log ((m + 2 : ℕ) : ℝ) :=
    div_nonneg zero_le_one (Real.log_nonneg (by norm_cast; omega))
  calc ∑ i ∈ Finset.range m, f i ≤ ∑ i ∈ Finset.range (m + 3), f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hf0 i)
    _ ≤ _ := key m
    _ ≤ _ := by linarith
end GlobalTheory.MangoldtSeries
