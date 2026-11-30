-- Prove2me | solution 1 for GlobalTheory.CellDens.DNorm.norm_torD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:08:07.833129+00:00
-- url     : https://prove2.me/submissions/1f042837-092c-4e86-a0b2-74494fac49ae

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterizationStatement
import Definitions.hex_1b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSkewAndFrobenius
import Theorems.hex_a6.hex_3e.Thm_GlobalTheory_CellDens_DNorm_sw_val
import Theorems.hex_47.hex_67.Thm_GlobalTheory_CellDens_DNorm_sw_sw
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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


section
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.CellDens.DNorm
variable {k r : ℕ}
private lemma norm_sq_torD_diag_eq (x : Fin r → ℂ) (i : Fin (2 * r + k + 1)) :
    ‖torD k r x i i‖ ^ 2 = (if h : i.val < r then ‖x ⟨i.val, h⟩‖ ^ 2 else 0) +
      (if h : (sw k r i).val < r then ‖x ⟨(sw k r i).val, h⟩‖ ^ 2 else 0) := by
  have hi := i.isLt
  have hs := sw_val (k := k) (r := r) i
  unfold torD
  rw [Matrix.diagonal_apply_eq]
  split_ifs at hs <;> split_ifs <;> (try simp only [hs]) <;> (try simp only [norm_neg, norm_star, norm_zero, add_zero, zero_add]) <;>
    first | rfl | omega | norm_num
end GlobalTheory.CellDens.DNorm
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.DNorm
variable {k r : ℕ}
namespace GlobalTheory.CellDens.DNorm
theorem _root_.solution (x : Fin r → ℂ) : ∑ i, ∑ j, ‖torD k r x i j‖ ^ 2 = 2 * ∑ a, ‖x a‖ ^ 2 := by
  have hoff : ∀ i j : Fin (2 * r + k + 1), i ≠ j → torD k r x i j = 0 := fun i j h => by
    unfold torD
    exact Matrix.diagonal_apply_ne _ h
  have h1 : ∀ i, ∑ j, ‖torD k r x i j‖ ^ 2 = ‖torD k r x i i‖ ^ 2 := fun i => by
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      rw [hoff i j (Ne.symm hj), norm_zero]
      ring
    · intro h
      exact absurd (Finset.mem_univ i) h
  simp only [h1, norm_sq_torD_diag_eq, Finset.sum_add_distrib]
  have hsw : (∑ i : Fin (2 * r + k + 1), if h : (sw k r i).val < r then ‖x ⟨(sw k r i).val, h⟩‖ ^ 2 else 0) =
      ∑ i : Fin (2 * r + k + 1), if h : i.val < r then ‖x ⟨i.val, h⟩‖ ^ 2 else 0 :=
    Equiv.sum_comp (Function.Involutive.toPerm (sw k r) (fun i => sw_sw i))
      (fun i : Fin (2 * r + k + 1) => if h : i.val < r then ‖x ⟨i.val, h⟩‖ ^ 2 else 0)
  have hG : (∑ i : Fin (2 * r + k + 1), if h : i.val < r then ‖x ⟨i.val, h⟩‖ ^ 2 else 0) =
      ∑ a, ‖x a‖ ^ 2 := by
    refine (Fin.sum_univ_eq_sum_range (fun n => if h : n < r then ‖x ⟨n, h⟩‖ ^ 2 else 0) _).trans ?_
    rw [show 2 * r + k + 1 = r + (r + k + 1) by ring, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := Finset.range (r + k + 1)) (fun n _ => dif_neg (by omega)), add_zero]
    refine (Fin.sum_univ_eq_sum_range (fun n => if h : n < r then ‖x ⟨n, h⟩‖ ^ 2 else 0) r).symm.trans ?_
    exact Finset.sum_congr rfl fun a _ => dif_pos a.isLt
  rw [hsw, hG]
  ring
end GlobalTheory.CellDens.DNorm
