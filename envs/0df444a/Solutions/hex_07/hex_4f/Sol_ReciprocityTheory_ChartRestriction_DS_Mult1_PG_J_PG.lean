-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.PG_J_PG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:38.34341+00:00
-- url     : https://prove2.me/submissions/654a2ca3-2d0d-4ed8-9cc1-4211c566ebc1

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
import Theorems.hex_39.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Jm_epsG
import Theorems.hex_1c.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_PJP_apply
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



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (k r : ℕ) : PG k r * Formalism.REAL.Jm (epsG k r) * PG k r = Formalism.QuantumDeterminants.Hpk k r := by
  rw [Jm_epsG]
  ext i j
  rw [PJP_apply]
  have h2 := sq2_mul_sq2_eq_half
  have hi := i.isLt
  have hj := j.isLt
  have hr := val_rev_eq_sub k r i
  simp only [Formalism.QuantumDeterminants.Hpk, Fin.ext_iff, hr]
  rcases lt_or_ge i.val r with h1 | h1
  · have : dG k r i = sq2 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : cG k r i = sq2 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : eG k r i = 1 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : dG k r (Fin.rev i) = -sq2 := by
      simp only [dG, cG, eG, hr]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : eG k r (Fin.rev i) = -1 := by
      simp only [dG, cG, eG, hr]
      split_ifs <;> first | rfl | omega
    rw [this]
    split_ifs <;> first | omega | ring1 | linear_combination (2:ℂ) * h2 | linear_combination (-2:ℂ) * h2 | linear_combination h2 | linear_combination (-1:ℂ) * h2
  rcases lt_or_ge i.val (r + k) with h3 | h3
  · have : dG k r i = 1 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : cG k r i = 0 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : eG k r i = 1 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    split_ifs <;> first | omega | ring1 | linear_combination (2:ℂ) * h2 | linear_combination (-2:ℂ) * h2 | linear_combination h2 | linear_combination (-1:ℂ) * h2
  rcases eq_or_lt_of_le h3 with h4 | h4
  · have : dG k r i = 1 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : cG k r i = 0 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : eG k r i = -1 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    split_ifs <;> first | omega | ring1 | linear_combination (2:ℂ) * h2 | linear_combination (-2:ℂ) * h2 | linear_combination h2 | linear_combination (-1:ℂ) * h2
  · have : dG k r i = -sq2 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : cG k r i = sq2 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : eG k r i = -1 := by
      simp only [dG, cG, eG]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : dG k r (Fin.rev i) = sq2 := by
      simp only [dG, cG, eG, hr]
      split_ifs <;> first | rfl | omega
    rw [this]
    have : eG k r (Fin.rev i) = 1 := by
      simp only [dG, cG, eG, hr]
      split_ifs <;> first | rfl | omega
    rw [this]
    split_ifs <;> first | omega | ring1 | linear_combination (2:ℂ) * h2 | linear_combination (-2:ℂ) * h2 | linear_combination h2 | linear_combination (-1:ℂ) * h2
end ReciprocityTheory.ChartRestriction.DS.Mult1
