-- Prove2me | solution 1 for GlobalTheory.SgInf.FrameBound.uni_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:58:29.253592+00:00
-- url     : https://prove2.me/submissions/cc2ea4eb-a9a1-43df-8ad8-979febef71f0

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLowerLe
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLowerUnitriangularMulUpperTriangular
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisMore
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Theorems.hex_00.hex_9b.Thm_GlobalTheory_SgInf_FrameBound_exists_ldu
import Theorems.hex_6a.hex_46.Thm_GlobalTheory_SgInf_FrameBound_upUni_mul
import Theorems.hex_55.hex_4f.Thm_GlobalTheory_SgInf_FrameBound_loUni_iff
import Theorems.hex_d5.hex_f5.Thm_GlobalTheory_SgInf_FrameBound_det_upUni
import Theorems.hex_ee.hex_29.Thm_GlobalTheory_SgInf_FrameBound_det_loUni
import Theorems.hex_be.hex_b0.Thm_GlobalTheory_SgInf_FrameBound_norm_mul_apply_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cc.hex_57.Thm_GlobalTheory_SgInf_LduBound_ldu_bound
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.LeadingMinorInv
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FrameBound
namespace GlobalTheory.SgInf.FrameBound
theorem _root_.solution (m : ℕ) (B0 δ : ℝ) (hB0 : 1 ≤ B0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, ∀ (Z P Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (B : ℝ), IsUpUni P → IsUpUni Q → 1 ≤ B →
      (∀ i j, ‖Z i j‖ ≤ B) → (∀ i j, ‖(Pᴴ * Z * Q) i j‖ ≤ B0) → (∀ l, δ ≤ ‖mnr Z l‖) →
      ∀ i j, ‖P i j‖ ≤ K * B ^ (m * (m + 1)) ∧ ‖Q i j‖ ≤ K * B ^ (m * (m + 1)) := by
  obtain ⟨c, hc, H⟩ := GlobalTheory.SgInf.LduBound.ldu_bound m
  refine ⟨((m + 1 : ℕ) : ℝ) * ((c * B0 ^ (m + 1) / δ) * (c / δ ^ m)), ?_⟩
  intro Z P Q B hP hQ hB hZ hZ0 hmin
  obtain ⟨L, U, t, hL, hU, e, hm⟩ := exists_ldu Z (fun l h => by
    have := hmin l
    rw [h, norm_zero] at this
    exact absurd hδ (not_lt.2 this))
  have ht : ∀ l : Fin (m + 1), δ ≤ ‖∏ i ∈ Finset.Iic l, t i‖ := fun l => hm l ▸ hmin l
  have hL0 : IsLoUni (Pᴴ * L) := by
    rw [loUni_iff, conjTranspose_mul, conjTranspose_conjTranspose]
    exact upUni_mul (loUni_iff.1 hL) hP
  have hU0 : IsUpUni (U * Q) := upUni_mul hU hQ
  have H1 := H L U t B δ hL hU hB hδ hδ1 ht (e ▸ hZ)
  have H0 := H (Pᴴ * L) (U * Q) t B0 δ hL0 hU0 hB0 hδ hδ1 ht (by
    intro i j
    have := hZ0 i j
    rw [e] at this
    simpa only [Matrix.mul_assoc] using this)
  have eP : Pᴴ = Pᴴ * L * L⁻¹ := by
    rw [Matrix.mul_assoc, mul_nonsing_inv _ (by rw [det_loUni hL]; exact isUnit_one), Matrix.mul_one]
  have eQ : Q = U⁻¹ * (U * Q) := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ (by rw [det_upUni hU]; exact isUnit_one), Matrix.one_mul]
  have ek : ((m + 1 : ℕ) : ℝ) * ((c * B0 ^ (m + 1) / δ) * (c / δ ^ m)) * B ^ (m * (m + 1)) =
      ((m + 1 : ℕ) : ℝ) * ((c * B0 ^ (m + 1) / δ) * (c * (B ^ (m + 1) / δ) ^ m)) := by
    rw [div_pow, ← pow_mul, mul_comm (m + 1) m]; ring
  intro i j
  rw [ek]
  constructor
  · have := norm_mul_apply_le (Pᴴ * L) L⁻¹ _ _ (fun i j => (H0 i j).1) (fun i j => (H1 i j).2.2.1) j i
    rw [← eP] at this
    simpa using this
  · have := norm_mul_apply_le U⁻¹ (U * Q) _ _ (fun i j => (H1 i j).2.2.2) (fun i j => (H0 i j).2.1) i j
    rw [← eQ, mul_comm (c * _) _] at this
    exact this
end GlobalTheory.SgInf.FrameBound
