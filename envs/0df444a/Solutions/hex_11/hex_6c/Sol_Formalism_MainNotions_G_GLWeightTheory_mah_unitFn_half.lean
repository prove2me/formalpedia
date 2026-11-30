-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_unitFn_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:17:43.817146+00:00
-- url     : https://prove2.me/submissions/f368373d-8ec0-4fd8-a02a-9862b2adea0d

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_5c.hex_49.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_running
import Theorems.hex_c2.hex_44.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_inv
import Theorems.hex_ee.hex_ab.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_dU
import Theorems.hex_3b.hex_8d.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_one_add
import Theorems.hex_05.hex_ec.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_cUnit_zero
import Theorems.hex_49.hex_24.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_cUnit_succ
import Theorems.hex_8d.hex_10.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_unitFn_ff
import Theorems.hex_b5.hex_6c.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_unitFn_ft
import Theorems.hex_91.hex_81.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_unitFn_tf
import Theorems.hex_56.hex_12.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_unitFn_tt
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



set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h : HdU p) (u : UnitFn) (hu : u.rho < p ^ (u.t + 1)) :
    Dec p (1 / 2) 0 (unitFn p u) := by
  have := Fact.mk hp
  obtain ⟨t, rho, isC, inv⟩ := u
  simp only at hu
  have hP : 1 ≤ p ^ (t + 1) := Nat.one_le_pow _ _ hp.pos
  have hd := mah_dU h t rho hu
  have hd' := mah_dU h t (p ^ (t + 1) - 1) (by omega)
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  cases isC <;> cases inv
  · rw [mah_unitFn_ff]
    have e : (fun m => dUnit (p ^ (t + 1)) m rho) = fun n => 1 + (dUnit (p ^ (t + 1)) n rho - 1) := by
      funext n; ring
    rw [e]
    exact mah_one_add half.le hd
  · rw [mah_unitFn_ft]
    have e : (fun m => (dUnit (p ^ (t + 1)) m rho)⁻¹) =
        fun n => 1 + ((1 + (dUnit (p ^ (t + 1)) n rho - 1))⁻¹ - 1) := by
      funext n; ring
    rw [e]
    exact mah_one_add half.le (mah_inv half hd)
  · rw [mah_unitFn_tf]
    exact mah_running half.le (fun m => cUnit (p ^ (t + 1)) m)
      (fun n => dUnit (p ^ (t + 1)) n (p ^ (t + 1) - 1) - 1) (mah_cUnit_zero _)
      (fun n => mah_cUnit_succ _ n hP) hd'
  · rw [mah_unitFn_tt]
    refine mah_running half.le (fun m => (cUnit (p ^ (t + 1)) m)⁻¹)
      (fun n => (1 + (dUnit (p ^ (t + 1)) n (p ^ (t + 1) - 1) - 1))⁻¹ - 1) ?_ (fun n => ?_)
      (mah_inv half hd')
    · simp [mah_cUnit_zero]
    · rw [mah_cUnit_succ _ n hP, mul_inv]
      congr 1
      ring
end Formalism.MainNotions.G.GLWeightTheory
