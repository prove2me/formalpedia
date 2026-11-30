-- Prove2me | solution 1 for PI.WBL.Cv.n_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:44:04.94134+00:00
-- url     : https://prove2.me/submissions/27b242ec-33cc-4ab0-995d-a33f9c499294

import Definitions.hex_40.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_SfiniteMuN
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Theorems.hex_9b.hex_06.Thm_PI_WBL_Cv_uh_inv
import Theorems.hex_cc.hex_af.Thm_PI_WBL_Cv_col_eq
import Theorems.hex_09.hex_6d.Thm_PI_WBL_Cv_maps_low
import Theorems.hex_26.hex_cf.Thm_PI_WBL_Cv_onto_low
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
namespace PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
section Grp
variable {k r : ℕ}
private lemma mem_lowS_of_apply_mem_lowS {g : Mx k r} (hg : g⁻¹ * g = 1) {a : ℕ}
    (hmaps : ∀ y ∈ lowS k r a, g *ᵥ y ∈ lowS k r a) (x : Fin (2 * r + k + 1) → ℂ)
    (hx : g *ᵥ x ∈ lowS k r a) : x ∈ lowS k r a := by
  obtain ⟨x', hx', he⟩ := onto_low hg hmaps _ hx
  have h3 : x' = x := by
    have h2 := congrArg (fun v => g⁻¹ *ᵥ v) he
    simp only [Matrix.mulVec_mulVec, hg, Matrix.one_mulVec] at h2
    exact h2
  rw [← h3]
  exact hx'
end Grp
end PI.WBL.Cv
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ}
namespace PI.WBL.Cv
theorem _root_.solution {n : Mx k r} (hn : n ∈ Nset k r) : n⁻¹ ∈ Nset k r := by
  unfold Nset at hn ⊢
  simp only [Set.mem_setOf_eq] at hn ⊢
  obtain ⟨hU, hcol, hmid⟩ := hn
  obtain ⟨h1, h2, hUi⟩ := uh_inv hU
  have key : ∀ a ≤ r, ∀ c, n *ᵥ bvec c - bvec c ∈ lowS k r a →
      n⁻¹ *ᵥ bvec c - bvec c ∈ lowS k r a := by
    intro a har c hc
    apply mem_lowS_of_apply_mem_lowS h2 (maps_low hcol har)
    have e : n *ᵥ (n⁻¹ *ᵥ bvec c - bvec c) = -(n *ᵥ bvec c - bvec c) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      abel
    rw [e]
    exact (lowS k r a).neg_mem hc
  refine ⟨hUi, fun a i hi => ?_, fun i j hj1 hj2 hi => ?_⟩
  · have h3 : ∀ i' : Fin (2 * r + k + 1), a.val ≤ i'.val →
        (n⁻¹ *ᵥ bvec (eI k r a) - bvec (eI k r a)) i' = 0 := by
      apply key a.val a.isLt.le
      show ∀ i' : Fin (2 * r + k + 1), a.val ≤ i'.val →
        (n *ᵥ bvec (eI k r a) - bvec (eI k r a)) i' = 0
      intro i' hi'
      have h5 : (n *ᵥ bvec (eI k r a)) i' = n i' (eI k r a) := by rw [col_eq]
      rw [Pi.sub_apply, h5, hcol a i' hi']
      unfold bvec
      rw [Pi.single_apply, sub_self]
    have h4 := h3 i hi
    have h5 : (n⁻¹ *ᵥ bvec (eI k r a)) i = n⁻¹ i (eI k r a) := by rw [col_eq]
    rw [Pi.sub_apply, h5, sub_eq_zero] at h4
    rw [h4]
    unfold bvec
    rw [Pi.single_apply]
  · have h3 : ∀ i' : Fin (2 * r + k + 1), r ≤ i'.val →
        (n⁻¹ *ᵥ bvec j - bvec j) i' = 0 := by
      apply key r le_rfl
      show ∀ i' : Fin (2 * r + k + 1), r ≤ i'.val → (n *ᵥ bvec j - bvec j) i' = 0
      intro i' hi'
      have h5 : (n *ᵥ bvec j) i' = n i' j := by rw [col_eq]
      rw [Pi.sub_apply, h5, hmid i' j hj1 hj2 hi']
      unfold bvec
      rw [Pi.single_apply, sub_self]
    have h4 := h3 i hi
    have h5 : (n⁻¹ *ᵥ bvec j) i = n⁻¹ i j := by rw [col_eq]
    rw [Pi.sub_apply, h5, sub_eq_zero] at h4
    rw [h4]
    unfold bvec
    rw [Pi.single_apply]
end PI.WBL.Cv
