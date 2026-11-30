-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.twisted_column_upper_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:23:11.319935+00:00
-- url     : https://prove2.me/submissions/030e4849-446b-4a55-a955-bdd43a2e0a0d

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_19.hex_37.Thm_Formalism_MainNotions_LemmaBAlt_sum_V_mul_U_eq_one
import Theorems.hex_ef.hex_9b.Thm_Formalism_MainNotions_LemmaBAlt_twist_column_kernel_eq_lambda
import Theorems.hex_16.hex_b8.Thm_Formalism_MainNotions_LemmaBAlt_column_kernel_support_degree
import Theorems.hex_a8.hex_5c.Thm_Formalism_MainNotions_LemmaBAlt_total_contraction_zero_of_empty_support
import Theorems.hex_e0.hex_99.Thm_Formalism_MainNotions_LemmaBAlt_total_wedge_zero_of_top_support
import Theorems.hex_73.hex_2d.Thm_Formalism_MainNotions_LemmaBAlt_lambda_eq_self_of_contraction_zero
import Theorems.hex_27.hex_a0.Thm_Formalism_MainNotions_LemmaBAlt_lambda_eq_smul_of_total_wedge_zero
import Theorems.hex_6b.hex_4e.Thm_Formalism_MainNotions_LemmaBAlt_components_in_filtration_lambda
import Theorems.hex_1f.hex_17.Thm_Formalism_MainNotions_LemmaBAlt_components_in_filtration_smul
import Theorems.hex_0e.hex_82.Thm_Formalism_MainNotions_LemmaBAlt_twist_column_mem_filtration
import Theorems.hex_f0.hex_88.Thm_Formalism_MainNotions_LemmaBAlt_twist_row_mem_filtration
import Theorems.hex_90.hex_43.Thm_Formalism_MainNotions_LemmaBAlt_laurent_power_mem_filtration
import Theorems.hex_04.hex_5c.Thm_Formalism_MainNotions_LemmaBAlt_column_kernel_in_filtration_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7f.hex_5b.Thm_Formalism_MainNotions_LemmaBAlt_column_height_lt_iff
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution [NeZero n] {B : Fin N → ℕ} (Pa : PPath n N LL B) (S : Set (Fin N)) (c : ℤ) (j0 : ℕ)
    (hj0 : j0 < N + 1) (hS : ∀ l : Fin N, l.val < j0 → l ∈ S) :
    ComponentsInFiltration (laurentDegreeFiltration N n (-1)) (-columnBoundEntry (Pa.mu ⟨j0, hj0⟩ 0) c)
      (fun J => twistSub (R := ℤ) LL S (0 : Fin n) (Kcol ℤ Pa.mu c j0 J)) := by
  rw [funext (twist_column_kernel_eq_lambda LL S (0 : Fin n) Pa c j0 hS)]
  have hK0 := column_kernel_in_filtration_zero (N := N) (-1) Pa.mu c j0
  have hSu := column_kernel_support_degree (GLLaurent ℤ n) Pa c j0 hj0
  have hiff := column_height_lt_iff (Pa.dom ⟨j0, hj0⟩) c (0 : Fin n)
  have hz : ((0 : Fin n) : ℕ) = 0 := Fin.val_zero n
  rw [hz] at hiff
  unfold columnLambdaOperator columnBoundEntry
  unfold columnDegree at hSu
  by_cases hc : 1 ≤ c
  · rw [if_pos hc, if_pos hc]
    rw [if_pos hc] at hSu
    by_cases hx : c ≤ Pa.mu ⟨j0, hj0⟩ 0
    · rw [if_pos hx]
      exact components_in_filtration_lambda _ _ _ (twist_column_mem_filtration (-1) _) (twist_row_mem_filtration (-1) _) (laurent_power_mem_filtration (N := N) (n := n) (-1) 1) (by norm_num)
        (by norm_num) hK0
    · rw [if_neg hx, neg_zero]
      have hn : colH (Pa.mu ⟨j0, hj0⟩) c = 0 := by
        by_contra h; exact hx (hiff.1 (Nat.pos_of_ne_zero h))
      rw [hn] at hSu
      rw [lambda_eq_self_of_contraction_zero _ _ _ (total_contraction_zero_of_empty_support _ hSu)]
      exact hK0
  · rw [if_neg hc, if_neg hc]
    rw [if_neg hc] at hSu
    by_cases hx : c ≤ Pa.mu ⟨j0, hj0⟩ 0
    · rw [if_neg (not_not.2 hx), neg_zero]
      exact components_in_filtration_lambda _ _ _ (twist_row_mem_filtration (-1) _) (twist_column_mem_filtration (-1) _) (laurent_power_mem_filtration (N := N) (n := n) (-1) (-1)) (by norm_num)
        le_rfl hK0
    · rw [if_pos hx]
      have hn : n - colH (Pa.mu ⟨j0, hj0⟩) c = n := by
        have : colH (Pa.mu ⟨j0, hj0⟩) c = 0 := by
          by_contra h; exact hx (hiff.1 (Nat.pos_of_ne_zero h))
        omega
      rw [hn] at hSu
      rw [lambda_eq_smul_of_total_wedge_zero _ _ _ (sum_V_mul_U_eq_one _) (total_wedge_zero_of_top_support _ hSu)]
      exact components_in_filtration_smul _ (by simpa using laurent_power_mem_filtration (N := N) (n := n) (-1) (-1)) hK0
end Formalism.MainNotions.LemmaBAlt
