-- Prove2me | solution 1 for PI.LocMassTypW.gram_matrix_unitary_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:46:31.388632+00:00
-- url     : https://prove2.me/submissions/fd77ab0d-6834-42bd-849d-48c502f17f64

import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
import Theorems.hex_08.hex_02.Thm_PI_LocMassTypW_WGramP_hform_sum_left
import Theorems.hex_cd.hex_07.Thm_PI_LocMassTypW_WGramP_hform_sum_right
import Theorems.hex_e8.hex_e1.Thm_PI_LocMassTypW_WGramP_hermitian_form_standard_frame_vanishes
import Theorems.hex_f0.hex_6f.Thm_PI_LocMassTypW_WGramP_hR_ratV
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
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix WGramP
open scoped TensorProduct
namespace PI.LocMassTypW
theorem _root_.solution : GramU := by
  classical
  intro F E _ _ _ _ _ σ n J ψ v r P T hStd hP x a b
  have hCM := hStd.1
  have hJ := hStd.2.1
  set Y : Fin (r + 1) → Fin n → Fv F v ⊗[F] E := fun c => ratV (F := F) (Fv F v) (F0 P c) with hY
  have hG0 : ∀ c d, ¬ (c = Fin.last r ∧ d = Fin.last r) → hR (Fv F v) σ J (Y c) (Y d) = 0 := by
    intro c d hcd
    rw [hY]
    simp only
    rw [hR_ratV, hermitian_form_standard_frame_vanishes σ J hCM hJ P T hP c d hcd, map_zero]
  have hlast : ∀ c, uMat v x (Fin.last r) c = if c = Fin.last r then 1 else 0 := by
    intro c
    by_cases hc : c = Fin.last r
    · subst hc; simp [uMat]
    · have hlt : c < Fin.last r := lt_of_le_of_ne (Fin.le_last c) hc
      simp only [uMat, if_neg hc, if_neg (Ne.symm hc), dif_neg (not_lt_of_gt hlt)]
  show Formalism.UG.hform _ _ (∑ c, uMat v x c a • Y c) (∑ c, uMat v x c b • Y c) =
    Formalism.UG.hform _ _ (Y a) (Y b)
  rw [hform_sum_left]
  simp only [hform_sum_right]
  have hinner : ∀ c, ∑ d, uMat v x d b * Formalism.UG.hform (sigR (Fv F v) σ) (JR (Fv F v) J) (Y c) (Y d) =
      uMat v x (Fin.last r) b * hR (Fv F v) σ J (Y c) (Y (Fin.last r)) := by
    intro c
    rw [Finset.sum_eq_single (Fin.last r)]
    · rfl
    · intro d _ hd
      rw [show Formalism.UG.hform (sigR (Fv F v) σ) (JR (Fv F v) J) (Y c) (Y d) = hR (Fv F v) σ J (Y c) (Y d)
        from rfl, hG0 c d (fun h => hd h.2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hinner]
  rw [Finset.sum_eq_single (Fin.last r)]
  · rw [hlast, hlast]
    show _ = hR (Fv F v) σ J (Y a) (Y b)
    by_cases ha : a = Fin.last r
    · by_cases hb : b = Fin.last r
      · subst ha; subst hb; simp
      · rw [if_neg hb, hG0 a b (fun h => hb h.2)]; simp
    · rw [if_neg ha, hG0 a b (fun h => ha h.1)]; simp
  · intro c _ hc
    rw [hG0 c (Fin.last r) (fun h => hc h.1), mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end PI.LocMassTypW
