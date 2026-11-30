-- Prove2me | solution 1 for GlobalTheory.Amp.NormGram.Yv_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:55:34.416185+00:00
-- url     : https://prove2.me/submissions/66bde74c-696c-4ac5-b1df-fa731c0f5461

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberNormalFormEqGramProjection
import Theorems.hex_d1.hex_48.Thm_GlobalTheory_Amp_NormGram_HH
import Theorems.hex_7d.hex_80.Thm_GlobalTheory_Amp_NormGram_HbHb
import Theorems.hex_ee.hex_4d.Thm_GlobalTheory_Amp_NormGram_unit_of_UH
import Theorems.hex_0e.hex_06.Thm_GlobalTheory_Amp_NormGram_of_Xst
import Theorems.hex_f1.hex_74.Thm_GlobalTheory_Amp_NormGram_rW_u
import Theorems.hex_b5.hex_ad.Thm_GlobalTheory_Amp_NormGram_rS_u
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_Amp_NormGram_rW_p
import Theorems.hex_e8.hex_4b.Thm_GlobalTheory_Amp_NormGram_rS_p
import Theorems.hex_14.hex_6b.Thm_GlobalTheory_Amp_NormGram_rW_m
import Theorems.hex_e9.hex_e1.Thm_GlobalTheory_Amp_NormGram_rS_m
import Theorems.hex_4e.hex_c9.Thm_GlobalTheory_Amp_NormGram_gramProj_mid
import Theorems.hex_9f.hex_15.Thm_GlobalTheory_Amp_NormGram_gramProj_comb
import Theorems.hex_ff.hex_5e.Thm_GlobalTheory_Amp_NormGram_mem_sup
import Theorems.hex_40.hex_4d.Thm_GlobalTheory_Amp_NormGram_Cm_det
import Theorems.hex_23.hex_79.Thm_GlobalTheory_Amp_NormGram_gram_ne
import Theorems.hex_20.hex_ac.Thm_GlobalTheory_Amp_NormGram_mem_Pz
import Theorems.hex_8f.hex_b6.Thm_GlobalTheory_Amp_NormGram_finrank_Pz
import Theorems.hex_14.hex_30.Thm_GlobalTheory_Amp_NormGram_mem_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_22.hex_70.Thm_GlobalTheory_Amp_Rad_mEmb_mem
import Theorems.hex_b9.hex_28.Thm_GlobalTheory_Amp_Rad_pEl_mem_UH
import Theorems.hex_74.hex_08.Thm_GlobalTheory_Amp_Rad_skewM_skew
import Theorems.hex_5c.hex_af.Thm_GlobalTheory_Amp_UEmb_uEmb_hom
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormGram
variable {k r : ℕ}
namespace GlobalTheory.Amp.NormGram
theorem _root_.solution : ∀ (k r : ℕ) (z z' : (Fin (2 * r + k + 1) → ℂ)) (g₀ : Mat k r) (β : Fin r → ℕ), 2 ≤ k → TwoFl k r z z' g₀ → IsNormal k r β g₀ → ∀ m ∈ UH (Hb k), ∃ P₀ : Submodule ℂ (EuclideanSpace ℂ (Fin (k + 1))), (Module.finrank ℂ P₀ = k - 2 ∨ Module.finrank ℂ P₀ = k - 1) ∧ ∀ (u : UT r → ℂ) (q : PPar k r) (a : Fin r → ℝ), (∀ b, 0 < a b) → Yv k r z z' g₀ (uEmb k r (upper u) * pOf k r q * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m) = gramProj P₀ fun b => m⁻¹ *ᵥ q.1 b := by
  intro k r z z' g β _ ht hn m hm
  have hmu := unit_of_UH HbHb hm
  obtain ⟨hD, hC⟩ := Cm_det ht hn
  refine ⟨Pz m (rW k r z') (rW k r (g⁻¹ *ᵥ z)), finrank_Pz hmu (gram_ne ht hn), fun u q a ha => ?_⟩
  obtain ⟨-, -, hU, hup⟩ := GlobalTheory.Amp.UEmb.uEmb_hom k r
  set U := upper u with hUdef
  set A : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun b => (a b : ℂ) with hA
  have hUd : U.det = 1 := (hup u).1
  have hUu : IsUnit U.det := by rw [hUd]; exact isUnit_one
  have hAu : IsUnit A.det := by
    rw [hA, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun b _ => Complex.ofReal_ne_zero.2 (ha b).ne'
  set x := uEmb k r U * pOf k r q * uEmb k r A * mEmb k r m with hx
  have hxu : IsUnit x.det := by
    simp only [hx, Matrix.det_mul]
    exact (((unit_of_UH HH (hU U hUu).1).mul (unit_of_UH HH (pEl_mem_UH _ _ (skewM_skew _ _)))).mul
      (unit_of_UH HH (hU A hAu).1)).mul (unit_of_UH HH (mEmb_mem m hm))
  have xS : ∀ v, rS k r (x *ᵥ v) = (U⁻¹)ᴴ *ᵥ ((A⁻¹)ᴴ *ᵥ rS k r v) := fun v => by
    simp only [hx, ← Matrix.mulVec_mulVec, pOf, rS_u, rS_p, rS_m]
  have xW : ∀ v, rW k r (x *ᵥ v) = m *ᵥ rW k r v + ∑ b, ((A⁻¹)ᴴ *ᵥ rS k r v) b • q.1 b := fun v => by
    simp only [hx, ← Matrix.mulVec_mulVec, pOf, rW_u, rW_p, rW_m, rS_u, rS_m]
  have hinv : ∀ M : Matrix (Fin r) (Fin r) ℂ, IsUnit M.det → ((M⁻¹)ᴴ).det ≠ 0 := fun M hM => by
    rw [Matrix.det_conjTranspose]
    exact star_ne_zero.2 (Matrix.isUnit_nonsing_inv_det M hM).ne_zero
  have hP : ∀ p, p ∈ Ppos k r z z' g x ↔ rE k r p.ofLp = 0 ∧ rS k r p.ofLp = 0 ∧
      WithLp.toLp 2 (rW k r p.ofLp) ∈ Pz m (rW k r z') (rW k r (g⁻¹ *ᵥ z)) := by
    intro p
    show (p.ofLp ∈ LinearMap.ker (Matrix.toLin' (Hpk k r - 1)) ∧
      Matrix.toLin' x p.ofLp ∈ Hcom k r z z' g ⊔ Xsp k r) ↔ _
    rw [mem_pos, Matrix.toLin'_apply, mem_sup hn hC, mem_Pz, xS, xW]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h5 := Matrix.eq_zero_of_mulVec_eq_zero (hinv A hAu)
        (Matrix.eq_zero_of_mulVec_eq_zero (hinv U hUu) h3)
      rw [h5] at h4 h1
      exact ⟨h1, h5, by simpa using h4, h2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rw [h1, h2]
      exact ⟨⟨rfl, h4⟩, by simp, by simpa using h3⟩
  set T : Matrix (Fin r) (Fin r) ℂ := -(Uᴴ * Cm k r g) with hT
  have hv : ∀ c, rW k r (x⁻¹ *ᵥ (g⁻¹ *ᵥ bvec (eI k r c))) = ∑ b, T b c • (m⁻¹ *ᵥ q.1 b) := by
    intro c
    set v := g⁻¹ *ᵥ bvec (eI k r c) with hv
    set y := x⁻¹ *ᵥ v with hy
    have hxy : x *ᵥ y = v := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hxu, Matrix.one_mulVec]
    have h1 := xS y
    have h2 := xW y
    rw [hxy] at h1 h2
    rw [(of_Xst (hn.2.1 c).1).2] at h2
    have h3 : (A⁻¹)ᴴ *ᵥ rS k r y = Uᴴ *ᵥ rS k r v := by
      rw [h1, Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hUu]
      simp
    have h4 : ∀ b, (Uᴴ *ᵥ rS k r v) b = -T b c := fun b => by
      simp [hT, Matrix.mul_apply, Matrix.mulVec, dotProduct, Cm, rS, hv]
    rw [h3] at h2
    have h5 : m *ᵥ rW k r y = ∑ b, T b c • q.1 b := by
      simp only [h4, neg_smul, Finset.sum_neg_distrib] at h2
      exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h2.symm))
    have h6 : rW k r y = m⁻¹ *ᵥ (m *ᵥ rW k r y) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hmu, Matrix.one_mulVec]
    rw [h6, h5, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  have hTd : ‖T.det‖ = ‖(Cm k r g).det‖ := by
    rw [hT, Matrix.det_neg, Matrix.det_mul, Matrix.det_conjTranspose, hUd]
    simp
  unfold Yv
  rw [gramProj_mid _ _ hP]
  simp only [hv]
  rw [gramProj_comb, hTd, hD]
  have := norm_ne_zero_iff.2 hC
  field_simp
end GlobalTheory.Amp.NormGram
