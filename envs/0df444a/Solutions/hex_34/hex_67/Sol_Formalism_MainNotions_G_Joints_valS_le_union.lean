-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.valS_le_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:14:02.178694+00:00
-- url     : https://prove2.me/submissions/3f23f54a-0824-424f-b094-4308a66ebb62

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_c4.hex_2a.Thm_Formalism_MainNotions_G_Joints_PGe_sum
import Theorems.hex_35.hex_97.Thm_Formalism_MainNotions_G_Joints_PGe_C
import Theorems.hex_e4.hex_1a.Thm_Formalism_MainNotions_G_Joints_PGe_X
import Theorems.hex_d2.hex_8e.Thm_Formalism_MainNotions_G_Joints_laurent_order_nonneg_mul
import Theorems.hex_1c.hex_3b.Thm_Formalism_MainNotions_G_Joints_PGe_aeval
import Theorems.hex_f2.hex_00.Thm_Formalism_MainNotions_G_Joints_le_valuation_iff_twist_order
import Theorems.hex_c7.hex_11.Thm_Formalism_MainNotions_G_Joints_withTop_le_add_of_forall
import Theorems.hex_a0.hex_b9.Thm_Formalism_MainNotions_G_Joints_LGe_twistMat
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
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} [NeZero n] (LL : Letters ι) (S V : Set ι)
    (hV : ∀ i ∈ V, LL.vec i = true) (F : MvPolynomial (ι × Fin n) R) :
    valS LL S F ≤ valS LL (S ∪ V) F := by
  have key : ∀ k : ℤ, (k : WithTop ℤ) ≤ valS LL S F → ((k - 0 : ℤ) : WithTop ℤ) ≤ valS LL (S ∪ V) F := by
    intro k hk
    rw [sub_zero, le_valuation_iff_twist_order]
    rw [le_valuation_iff_twist_order] at hk
    let g : ι × Fin n → MvPolynomial (ι × Fin n) (GLLaurent R n) := fun v =>
      if v.1 ∈ V ∧ v.1 ∉ S then ∑ b, C (twistMat R n (lastIdx n) 1 b v.2) * X (v.1, b) else X v
    have hg : ∀ v, PGe 0 (g v) := by
      intro v
      by_cases h : v.1 ∈ V ∧ v.1 ∉ S
      · simp only [g, if_pos h]
        exact PGe_sum _ _ _ fun b _ => laurent_order_nonneg_mul (PGe_C (LGe_twistMat R n _ 1 0 (by norm_num) le_rfl _ _)) (PGe_X _)
      · simp only [g, if_neg h]
        exact PGe_X _
    have hcomp : twistSub LL (S ∪ V) (lastIdx n) =
        (aeval g : MvPolynomial (ι × Fin n) (GLLaurent R n) →ₐ[GLLaurent R n]
          MvPolynomial (ι × Fin n) (GLLaurent R n)).toRingHom.comp
          (twistSub LL S (lastIdx n)) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [twistSub]
      · intro v
        by_cases hS : v.1 ∈ S
        · by_cases hv : LL.vec v.1 = true
          · simp [twistSub, hS, hv, g]
          · simp [twistSub, hS, hv, g]
        · by_cases hVv : v.1 ∈ V
          · simp [twistSub, hS, hVv, hV _ hVv, g]
          · simp [twistSub, hS, hVv, g]
    rw [hcomp]
    exact PGe_aeval g hg _ hk
  simpa using withTop_le_add_of_forall key
end Formalism.MainNotions.G.Joints
