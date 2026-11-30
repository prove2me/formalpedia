-- Prove2me | solution 1 for GlobalTheory.SmoothGlob.norm_mulVec_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:18.742116+00:00
-- url     : https://prove2.me/submissions/91c4fa28-c94a-4c4a-870c-0e58ac51a8b3

import Mathlib
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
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


attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply

set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix Filter
open scoped Topology
open GlobalTheory GlobalTheory.SmoothGlob
variable {n : ℕ}
namespace GlobalTheory.SmoothGlob
theorem _root_.solution (g : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ‖g *ᵥ v‖ ≤ (1 + hs g) * (n * ‖v‖) := by
  have hs0 : 0 ≤ hs g := by
    change 0 ≤ ∑ a, ∑ b, ‖g a b‖ ^ 2
    positivity

  have hent : ∀ i j, ‖g i j‖ ≤ 1 + hs g := by
    intro i j
    have hsq : ‖g i j‖ ^ 2 ≤ hs g := by
      change ‖g i j‖ ^ 2 ≤ ∑ a, ∑ b, ‖g a b‖ ^ 2
      have hrow : ‖g i j‖ ^ 2 ≤ ∑ b, ‖g i b‖ ^ 2 :=
        Finset.single_le_sum (f := fun b => ‖g i b‖ ^ 2) (fun b _ => by positivity) (Finset.mem_univ j)
      exact hrow.trans (Finset.single_le_sum (f := fun a => ∑ b, ‖g a b‖ ^ 2)
        (fun a _ => by positivity) (Finset.mem_univ i))
    nlinarith [sq_nonneg (‖g i j‖ - 1), norm_nonneg (g i j)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  change ‖∑ j, g i j * v j‖ ≤ _
  calc ‖∑ j, g i j * v j‖ ≤ ∑ j, ‖g i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (1 + hs g) * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hent i j) (norm_le_pi_norm v j) (norm_nonneg _) (by linarith)
    _ = (1 + hs g) * (n * ‖v‖) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
end GlobalTheory.SmoothGlob
