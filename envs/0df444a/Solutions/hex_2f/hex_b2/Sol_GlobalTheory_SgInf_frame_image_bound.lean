-- Prove2me | solution 1 for GlobalTheory.SgInf.frame_image_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:16:58.793028+00:00
-- url     : https://prove2.me/submissions/cb0a4e40-a251-471b-a4a7-158645992a50

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLowerLe
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLowerUnitriangularMulUpperTriangular
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisMore
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Theorems.hex_02.hex_ff.Thm_GlobalTheory_SgInf_FrameBound_uni_bound
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_SgInf_FrameBound_continuous_opn
import Theorems.hex_7c.hex_85.Thm_GlobalTheory_SgInf_FrameBound_one_le_opn
import Theorems.hex_0b.hex_bd.Thm_GlobalTheory_SgInf_FrameBound_eucl_frame_le
import Theorems.hex_ce.hex_7c.Thm_GlobalTheory_SgInf_FrameBound_exists_zhat_le
import Theorems.hex_f9.hex_ec.Thm_GlobalTheory_SgInf_FrameBound_mnr_ne_zero
import Theorems.hex_30.hex_c0.Thm_GlobalTheory_SgInf_FrameBound_continuous_mnr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup
import Theorems.hex_d9.hex_27.Thm_GlobalTheory_LeadingMinorInv_exists_S
import Theorems.hex_c1.hex_f1.Thm_GlobalTheory_LeadingMinorInv_minor_mul
import Theorems.hex_79.hex_0a.Thm_GlobalTheory_LeadingMinorInv_minor_mul_left
import Theorems.hex_27.hex_c4.Thm_GlobalTheory_LeadingMinorInv_zhat_eq
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg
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
open GlobalTheory GlobalTheory.SgInf
open FrameBound
namespace GlobalTheory.SgInf
theorem _root_.solution : ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (C : Set (Mat k r)), inWb k r z → inWb k r z' → 0 < Tz k r z → 0 < Tz k r z' → IsCompact C → C ⊆ Greg k r z z' → ∃ C0 : ℝ, ∀ γ ∈ C, ∀ s ∈ Sset k r z, ∀ s' ∈ Sset k r z', ∀ b : Fin (r + 1), eucl (s *ᵥ fvec k r z b) ≤ C0 * opn (s * γ * s'⁻¹) ^ (r * (r + 1)) ∧ eucl (s' *ᵥ fvec k r z' b) ≤ C0 * opn (s * γ * s'⁻¹) ^ (r * (r + 1)) := by
  intro k r z z' C hz hz' hT hT' hC hreg
  obtain ⟨c, hc, hZ⟩ := exists_zhat_le z z'
  obtain ⟨M, hM⟩ := hC.bddAbove_image continuous_opn.continuousOn
  have hd : ∀ l : Fin (r + 1), ∃ d : ℝ, 0 < d ∧ ∀ γ ∈ C, d ≤ ‖mnr (Zhat k r z z' γ) l‖ := fun l =>
    hC.exists_forall_le' (continuous_mnr z z' l).norm.continuousOn
      (fun γ hγ => norm_pos_iff.2 (mnr_ne_zero hz hz' hT hT' (hreg hγ) l))
  choose d hd0 hd using hd
  set δ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty d) with hδ
  have hδ0 : 0 < δ := lt_min one_pos ((Finset.lt_inf'_iff _).2 fun l _ => hd0 l)
  have hδd : ∀ l, δ ≤ d l := fun l => min_le_of_right_le (Finset.inf'_le _ (Finset.mem_univ l))
  obtain ⟨K, hK⟩ := uni_bound r (c * max 1 M) δ (one_le_mul_of_one_le_of_one_le hc (le_max_left _ _)) hδ0
    (min_le_left _ _)
  set e : ℝ := ∑ i, ∑ a, ‖flagMat k r z i a‖ with he
  set e' : ℝ := ∑ i, ∑ a, ‖flagMat k r z' i a‖ with he'
  have hH : IsUnit (Hpk k r).det := by
    have := congrArg Matrix.det (hpkFacts k r).2.1
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  obtain ⟨-, g2, g3⟩ := uHGroup _ (Hpk k r) hH
  refine ⟨max (e * (K * c ^ (r * (r + 1)))) (e' * (K * c ^ (r * (r + 1)))), ?_⟩
  intro γ hγ s hs s' hs' b
  obtain ⟨hu, P, hP, eP⟩ := exists_S k r z hz s hs
  obtain ⟨hu', Q, hQ, eQ⟩ := exists_S k r z' hz' s' hs'
  set x : Mat k r := s * γ * s'⁻¹ with hx
  have hxG : x ∈ GG k r := g2 _ (g2 _ hu _ (hreg hγ).1) _ (g3 s' hu').2
  have hx1 : 1 ≤ opn x := one_le_opn hxG
  have hxs : x * s' = s * γ := by
    rw [hx, Matrix.mul_assoc, nonsing_inv_mul _ (g3 s' hu').1, Matrix.mul_one]
  have eZ : Pᴴ * Zhat k r z z' x * Q = Zhat k r z z' γ := by
    have a : Zhat k r z z' (x * s') = Zhat k r z z' x * Q := by
      simp only [zhat_eq, Matrix.mul_assoc, eQ]
    have b : Zhat k r z z' γ = Pᴴ * Zhat k r z z' (s * γ) := by
      rw [zhat_eq, zhat_eq, ← Matrix.mul_assoc Pᴴ, ← conjTranspose_mul, ← eP]
      conv_lhs => rw [← hu]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [b, ← hxs, a, Matrix.mul_assoc]
  have hm : ∀ l, mnr (Zhat k r z z' x) l = mnr (Zhat k r z z' γ) l := fun l => by
    unfold mnr
    rw [← eZ, minor_mul _ _ _ hQ, minor_mul_left _ _ _ hP]
  have key := hK (Zhat k r z z' x) P Q (c * opn x)
    (fun i j => ⟨hP.1 i j, fun h => h ▸ hP.2 i⟩) (fun i j => ⟨hQ.1 i j, fun h => h ▸ hQ.2 i⟩)
    (one_le_mul_of_one_le_of_one_le hc hx1) (hZ x)
    (fun i j => by
      rw [eZ]
      exact (hZ γ i j).trans (mul_le_mul_of_nonneg_left
        (le_max_of_le_right (hM ⟨γ, hγ, rfl⟩)) (zero_le_one.trans hc)))
    (fun l => by rw [hm]; exact (hδd l).trans (hd l γ hγ))
  have hp : 0 ≤ opn x ^ (r * (r + 1)) := pow_nonneg (opn_nonneg _) _
  constructor
  · refine (eucl_frame_le z s P eP _ (fun i j => (key i j).1) b).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    rw [mul_pow]; ring
  · refine (eucl_frame_le z' s' Q eQ _ (fun i j => (key i j).2) b).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
    rw [mul_pow]; ring
end GlobalTheory.SgInf
