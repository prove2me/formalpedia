-- Prove2me | solution 1 for GlobalTheory.Amp.LemA.form_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:21:45.192358+00:00
-- url     : https://prove2.me/submissions/bbcb615d-00ec-4cf6-b6c7-ecf45366d021

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow
import Theorems.hex_1b.hex_83.Thm_GlobalTheory_Amp_LemA_herm_add_l
import Theorems.hex_45.hex_42.Thm_GlobalTheory_Amp_LemA_herm_add_r
import Theorems.hex_c9.hex_91.Thm_GlobalTheory_Amp_LemA_herm_smul_l
import Theorems.hex_4c.hex_3c.Thm_GlobalTheory_Amp_LemA_herm_smul_r
import Theorems.hex_b9.hex_95.Thm_GlobalTheory_Amp_LemA_herm_sum_l
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_Amp_LemA_herm_sum_r
import Theorems.hex_f6.hex_c7.Thm_GlobalTheory_Amp_LemA_herm_conj
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_Amp_LemA_herm_isom
import Theorems.hex_35.hex_b8.Thm_GlobalTheory_Amp_LemA_herm_cs
import Theorems.hex_cd.hex_3c.Thm_GlobalTheory_Amp_LemA_inner_eq_herm
import Theorems.hex_f3.hex_03.Thm_GlobalTheory_Amp_LemA_hpk_herm
import Theorems.hex_53.hex_e2.Thm_GlobalTheory_Amp_LemA_hpk_unit
import Theorems.hex_ba.hex_ae.Thm_GlobalTheory_Amp_LemA_herm_e_e
import Theorems.hex_3b.hex_e2.Thm_GlobalTheory_Amp_LemA_semidef
import Theorems.hex_43.hex_b7.Thm_GlobalTheory_Amp_LemA_herm_inv
import Theorems.hex_01.hex_f7.Thm_GlobalTheory_Amp_LemA_decomp
import Theorems.hex_62.hex_5b.Thm_GlobalTheory_Amp_LemA_fvec_cast
import Theorems.hex_32.hex_e2.Thm_GlobalTheory_Amp_LemA_alg
import Theorems.hex_a6.hex_c8.Thm_GlobalTheory_Amp_LemA_herm_self_norm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LemA
variable {k r : ℕ}
namespace GlobalTheory.Amp.LemA
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {γ x : Mat k r} (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hγ : γ ∈ GG k r) (hx : x ∈ GG k r) (hZ : IsUnit (Zm k r γ).det)
    (p : Ppos k r z z' γ x) (q : Ppos k r z' z γ⁻¹ (γ * x)) :
    ‖∑ a, ∑ b, ⟪(WithLp.toLp 2 (x⁻¹ *ᵥ (γ⁻¹ *ᵥ bvec (eI k r a))) : EuclideanSpace ℂ _), p.1⟫_ℂ *
      starRingEnd ℂ ⟪(WithLp.toLp 2 ((γ * x)⁻¹ *ᵥ (γ⁻¹⁻¹ *ᵥ bvec (eI k r b))) : EuclideanSpace ℂ _), q.1⟫_ℂ *
      (Zm k r γ)⁻¹ᵀ a b‖ ≤ 2 * ‖p‖ * ‖q‖ := by
  have hγγ : γ⁻¹⁻¹ = γ := Matrix.nonsing_inv_nonsing_inv _ ((uHGroup _ _ hpk_unit).2.2 γ hγ).1
  have hγx : γ * x ∈ GG k r := (uHGroup _ _ hpk_unit).2.1 γ hγ x hx
  obtain ⟨hp, w, hw, c, ep⟩ := decomp p
  obtain ⟨hq, y₂, hy₂, d, eq⟩ := decomp q
  set y₁ := γ *ᵥ w with hy₁
  set ξ₁ := ∑ a, c a • γ *ᵥ bvec (eI k r a) with hξ₁
  set ξ₂ := ∑ a, d a • bvec (eI k r a) with hξ₂
  have ep' : (γ * x) *ᵥ p.1.ofLp = y₁ + ξ₁ := by
    rw [← Matrix.mulVec_mulVec, ep, Matrix.mulVec_add, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hy₁, hξ₁]
  have a1 : ∀ a, herm (Hpk k r) y₁ (fvec k r z a) = 0 := fun a => by rw [hy₁, ← herm_inv hγ]; exact (hw a).2
  have a2 : ∀ a, herm (Hpk k r) y₁ (γ *ᵥ fvec k r z' a) = 0 := fun a => by rw [hy₁, herm_isom hγ]; exact (hw a).1
  have b1 : ∀ a, herm (Hpk k r) y₂ (fvec k r z a) = 0 := fun a => (hy₂ a).1
  have b2 : ∀ a, herm (Hpk k r) y₂ (γ *ᵥ fvec k r z' a) = 0 := fun a => by have := (hy₂ a).2; rwa [hγγ] at this
  have a1' : ∀ a, herm (Hpk k r) y₁ (bvec (eI k r a)) = 0 := fun a => by rw [← fvec_cast z]; exact a1 _
  have a2' : ∀ a, herm (Hpk k r) y₁ (γ *ᵥ bvec (eI k r a)) = 0 := fun a => by rw [← fvec_cast z']; exact a2 _
  have b1' : ∀ a, herm (Hpk k r) y₂ (bvec (eI k r a)) = 0 := fun a => by rw [← fvec_cast z]; exact b1 _
  have b2' : ∀ a, herm (Hpk k r) y₂ (γ *ᵥ bvec (eI k r a)) = 0 := fun a => by rw [← fvec_cast z']; exact b2 _
  have c11 : herm (Hpk k r) y₁ ξ₁ = 0 := by simp [hξ₁, herm_sum_r, herm_smul_r, a2']
  have c12 : herm (Hpk k r) y₁ ξ₂ = 0 := by simp [hξ₂, herm_sum_r, herm_smul_r, a1']
  have c21 : herm (Hpk k r) y₂ ξ₁ = 0 := by simp [hξ₁, herm_sum_r, herm_smul_r, b2']
  have c22 : herm (Hpk k r) y₂ ξ₂ = 0 := by simp [hξ₂, herm_sum_r, herm_smul_r, b1']
  have d11 : herm (Hpk k r) ξ₁ y₁ = 0 := by rw [← herm_conj hpk_herm, c11, star_zero]
  have d21 : herm (Hpk k r) ξ₁ y₂ = 0 := by rw [← herm_conj hpk_herm, c21, star_zero]
  have d22 : herm (Hpk k r) ξ₂ y₂ = 0 := by rw [← herm_conj hpk_herm, c22, star_zero]
  have e1 : herm (Hpk k r) ξ₁ ξ₁ = 0 := by
    simp [hξ₁, herm_sum_r, herm_smul_r, herm_sum_l, herm_smul_l, herm_isom hγ, herm_e_e]
  have e2 : herm (Hpk k r) ξ₂ ξ₂ = 0 := by
    simp [hξ₂, herm_sum_r, herm_smul_r, herm_sum_l, herm_smul_l, herm_e_e]
  have n1 : herm (Hpk k r) y₁ y₁ = ((‖p.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [← herm_self_norm hp, ← herm_isom hγx p.1.ofLp, ep', herm_add_l, herm_add_r, herm_add_r, c11, d11, e1]; ring
  have n2 : herm (Hpk k r) y₂ y₂ = ((‖q.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [← herm_self_norm hq, ← herm_isom hγx q.1.ofLp, eq, herm_add_l, herm_add_r, herm_add_r, c22, d22, e2]; ring
  have cs : ‖herm (Hpk k r) y₁ y₂‖ ≤ ‖p.1‖ * ‖q.1‖ :=
    herm_cs hpk_herm _ _ _ _ (norm_nonneg _) (norm_nonneg _) n1 n2 fun t =>
      semidef z _ hz hT fun a => by rw [herm_add_l, herm_smul_l, a1, b1]; ring
  have m1 : ⟪q.1, p.1⟫_ℂ = herm (Hpk k r) y₁ y₂ + herm (Hpk k r) ξ₁ ξ₂ := by
    rw [inner_eq_herm _ _ hp, ← herm_isom hγx p.1.ofLp, ep', eq, herm_add_l, herm_add_r, herm_add_r, c12, d21]; ring
  have u1 : ∀ a, ⟪(WithLp.toLp 2 (x⁻¹ *ᵥ (γ⁻¹ *ᵥ bvec (eI k r a))) : EuclideanSpace ℂ _), p.1⟫_ℂ =
      (Zm k r γ *ᵥ c) a := fun a => by
    rw [inner_eq_herm _ _ hp, WithLp.ofLp_toLp, herm_inv hx, herm_inv hγ, Matrix.mulVec_mulVec, ep', herm_add_l, a1',
      zero_add, hξ₁, herm_sum_l]
    simp only [herm_smul_l]
    simp only [Zm, Matrix.mulVec, dotProduct, mul_comm]
  have u2 : ∀ b, starRingEnd ℂ
      ⟪(WithLp.toLp 2 ((γ * x)⁻¹ *ᵥ (γ⁻¹⁻¹ *ᵥ bvec (eI k r b))) : EuclideanSpace ℂ _), q.1⟫_ℂ =
      (star d ᵥ* Zm k r γ) b := fun b => by
    rw [inner_eq_herm _ _ hq, WithLp.ofLp_toLp, herm_inv hγx, eq, show γ⁻¹⁻¹ *ᵥ bvec (eI k r b) = γ *ᵥ bvec (eI k r b) by rw [hγγ],
      herm_add_l, b2', zero_add, starRingEnd_apply, herm_conj hpk_herm, hξ₂, herm_sum_r]
    simp only [herm_smul_r]
    rfl
  have u3 : star d ⬝ᵥ (Zm k r γ *ᵥ c) = herm (Hpk k r) ξ₁ ξ₂ := by
    rw [hξ₂, herm_sum_r]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [herm_smul_r, hξ₁, herm_sum_l]
    simp only [herm_smul_l]
    simp only [Zm, Matrix.mulVec, dotProduct, mul_comm, Pi.star_apply]
  simp only [u1, u2]
  rw [alg _ hZ, u3, show herm (Hpk k r) ξ₁ ξ₂ = ⟪q.1, p.1⟫_ℂ - herm (Hpk k r) y₁ y₂ by rw [m1]; ring]
  have := norm_inner_le_norm (𝕜 := ℂ) q.1 p.1
  have h2 := norm_sub_le ⟪q.1, p.1⟫_ℂ (herm (Hpk k r) y₁ y₂)
  change _ ≤ 2 * ‖p.1‖ * ‖q.1‖
  nlinarith
end GlobalTheory.Amp.LemA
