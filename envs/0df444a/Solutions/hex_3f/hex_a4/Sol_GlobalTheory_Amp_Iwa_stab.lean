-- Prove2me | solution 1 for GlobalTheory.Amp.Iwa.stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:29:14.738219+00:00
-- url     : https://prove2.me/submissions/d7079f22-04ee-4071-8c2b-e5c80044c7d4

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlag
import Theorems.hex_d2.hex_e1.Thm_GlobalTheory_Amp_Iwa_UH_mul
import Theorems.hex_e5.hex_9b.Thm_GlobalTheory_Amp_Iwa_UH_det
import Theorems.hex_5e.hex_a5.Thm_GlobalTheory_Amp_Iwa_UH_inv
import Theorems.hex_3f.hex_ba.Thm_GlobalTheory_Amp_Iwa_Hb_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_Amp_Rad_H_ee
import Theorems.hex_0e.hex_1d.Thm_GlobalTheory_Amp_Rad_H_es
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_Amp_Rad_H_ew
import Theorems.hex_f8.hex_9e.Thm_GlobalTheory_Amp_Rad_H_se
import Theorems.hex_02.hex_79.Thm_GlobalTheory_Amp_Rad_H_ss
import Theorems.hex_2b.hex_23.Thm_GlobalTheory_Amp_Rad_H_sw
import Theorems.hex_47.hex_00.Thm_GlobalTheory_Amp_Rad_H_we
import Theorems.hex_49.hex_29.Thm_GlobalTheory_Amp_Rad_H_ws
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_Amp_Rad_H_ww
import Theorems.hex_8f.hex_22.Thm_GlobalTheory_Amp_Rad_Hb_apply
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_Amp_Rad_cases3
import Theorems.hex_2c.hex_24.Thm_GlobalTheory_Amp_Rad_eI_inj
import Theorems.hex_81.hex_8f.Thm_GlobalTheory_Amp_Rad_eI_ne_wI
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_Amp_Rad_esI_ne_eI
import Theorems.hex_ce.hex_b8.Thm_GlobalTheory_Amp_Rad_esI_ne_wI
import Theorems.hex_22.hex_70.Thm_GlobalTheory_Amp_Rad_mEmb_mem
import Theorems.hex_4f.hex_a5.Thm_GlobalTheory_Amp_Rad_mEmb_mul
import Theorems.hex_dc.hex_fc.Thm_GlobalTheory_Amp_Rad_mEmb_one
import Theorems.hex_b3.hex_8e.Thm_GlobalTheory_Amp_Rad_m_e
import Theorems.hex_5d.hex_97.Thm_GlobalTheory_Amp_Rad_m_we
import Theorems.hex_15.hex_a0.Thm_GlobalTheory_Amp_Rad_m_ww
import Theorems.hex_5a.hex_4e.Thm_GlobalTheory_Amp_Rad_middleSpaceLeviEmbedding_apply_es_row
import Theorems.hex_d5.hex_f2.Thm_GlobalTheory_Amp_Rad_sum3
import Theorems.hex_3d.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_inj
import Theorems.hex_c0.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_ne_eI
import Theorems.hex_12.hex_47.Thm_GlobalTheory_Amp_UEmb_eI_inj
import Theorems.hex_80.hex_32.Thm_GlobalTheory_Amp_UEmb_esI_ne_eI
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_Amp_UEmb_uEmb_mem
import Theorems.hex_7d.hex_6e.Thm_GlobalTheory_Amp_UEmb_uEmb_mul
import Theorems.hex_73.hex_1e.Thm_GlobalTheory_Amp_UEmb_uEmb_one
import Theorems.hex_4e.hex_e1.Thm_GlobalTheory_Amp_UEmb_u_ee
import Theorems.hex_4f.hex_b3.Thm_GlobalTheory_Amp_UEmb_u_em
import Theorems.hex_cb.hex_16.Thm_GlobalTheory_Amp_UEmb_u_me
import Theorems.hex_5f.hex_0c.Thm_GlobalTheory_Amp_UEmb_u_mm
import Theorems.hex_09.hex_9e.Thm_GlobalTheory_Amp_UEmb_u_se
import Theorems.hex_d4.hex_b3.Thm_GlobalTheory_Amp_UEmb_u_sm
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Iwa
open Rad
variable {k r : ℕ}
namespace GlobalTheory.Amp.Iwa
theorem _root_.solution (p : Mat k r) (hp : p ∈ GG k r) (a : Fin r → ℝ) (ha : ∀ b, 0 < a b)
    (h1 : ∀ (b : Fin r) (i : Fin (2 * r + k + 1)), b.val ≤ i.val → p i (eI k r b) = if i = eI k r b then (a b : ℂ) else 0) :
    ∃ n ∈ Nset k r, ∃ m ∈ UH (Hb k), p = n * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m := by
  have hp' : pᴴ * Hpk k r * p = Hpk k r := hp
  have ha0 : ∀ b, (a b : ℂ) ≠ 0 := fun b => by exact_mod_cast (ha b).ne'
  have hwe : ∀ j b, p (wI k r j) (eI k r b) = 0 := fun j b => by
    rw [h1 b _ (by have := b.2; simp only [wI]; omega), if_neg (wI_ne_eI _ _)]
  have hse : ∀ j b, p (esI k r j) (eI k r b) = 0 := fun j b => by
    rw [h1 b _ (by have := b.2; have := j.2; simp only [esI]; omega), if_neg (esI_ne_eI _ _)]
  have hsw : ∀ j b, p (esI k r b) (wI k r j) = 0 := by
    intro j b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      have := congrFun (congrFun hp' (eI k r b)) (wI k r j)
      simp only [Matrix.mul_apply, sum3, Matrix.conjTranspose_apply] at this
      simp [hwe, hse, H_ee, H_ew, H_es, H_we, H_ww, H_ws, H_se, H_sw, H_ss] at this
      rw [Finset.sum_eq_single b, h1 b _ le_rfl, if_pos rfl] at this
      · simpa [(ha b).ne'] using this
      · intro c _ hc
        rcases lt_or_gt_of_ne hc with h | h
        · rw [ih c h, mul_zero]
        · rw [h1 b _ h.le, if_neg (by rw [eI_inj]; exact hc)]; simp
      · simp
  let m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.of fun i j => p (wI k r i) (wI k r j)
  have hm : m ∈ UH (Hb k) := by
    show mᴴ * Hb k * m = Hb k
    ext i j
    have := congrFun (congrFun hp' (wI k r i)) (wI k r j)
    simp only [Matrix.mul_apply, sum3, Matrix.conjTranspose_apply] at this
    simp [hsw, H_ee, H_ew, H_es, H_we, H_ww, H_ws, H_se, H_sw, H_ss] at this
    simpa [Matrix.mul_apply, Hb_apply, m] using this
  have hmu := UH_det Hb_sq hm
  have hd : IsUnit (Matrix.diagonal fun b => (a b : ℂ)⁻¹).det := by
    rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun b _ => inv_ne_zero (ha0 b)
  have u_we : ∀ u j b, uEmb k r u (wI k r j) (eI k r b) = 0 := fun u j b => UEmb.u_me u b j
  have u_ew : ∀ u j b, uEmb k r u (eI k r b) (wI k r j) = 0 := fun u j b => UEmb.u_em u b j
  have u_sw : ∀ u j b, uEmb k r u (esI k r b) (wI k r j) = 0 := fun u j b => UEmb.u_sm u b j
  have u_ww : ∀ u i j, uEmb k r u (wI k r i) (wI k r j) = if i = j then 1 else 0 := fun u i j => UEmb.u_mm u i j
  refine ⟨p * mEmb k r m⁻¹ * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)⁻¹),
    ⟨UH_mul (UH_mul hp (mEmb_mem _ (UH_inv Hb_sq hm))) (UEmb.uEmb_mem _ hd), fun b i hi => ?_,
      fun i j g1 g2 g3 => ?_⟩, m, hm, ?_⟩
  · simp only [Matrix.mul_apply, sum3]
    simp [u_we, UEmb.u_ee, UEmb.u_se, m_e, middleSpaceLeviEmbedding_apply_es_row, m_we, Matrix.diagonal_apply, eI_inj, esI_ne_eI]
    rw [h1 b i hi]
    split_ifs
    · exact mul_inv_cancel₀ (ha0 b)
    · simp
  · induction j using cases3 with
    | h1 a => exact absurd a.2 (by simp only [eI] at g1; omega)
    | h3 a => exact absurd a.2 (by simp only [esI] at g2; omega)
    | h2 j =>
      simp only [Matrix.mul_apply, sum3]
      simp [u_ew, u_sw, u_ww, m_e, middleSpaceLeviEmbedding_apply_es_row, m_ww, eI_ne_wI, esI_ne_wI]
      induction i using cases3 with
      | h1 a => exact absurd a.2 (by simp only [eI] at g3; omega)
      | h2 i =>
        have := congrFun (congrFun (Matrix.mul_nonsing_inv m hmu) i) j
        simpa [Matrix.mul_apply, Matrix.one_apply, wI_inj, m] using this
      | h3 b => simp [hsw, esI_ne_wI]
  · have : (Matrix.diagonal fun b => (a b : ℂ)⁻¹) * (Matrix.diagonal fun b => (a b : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext b; exact inv_mul_cancel₀ (ha0 b)
    rw [Matrix.mul_assoc (p * _), ← UEmb.uEmb_mul, this, UEmb.uEmb_one, Matrix.mul_one, Matrix.mul_assoc,
      mEmb_mul, Matrix.nonsing_inv_mul _ hmu, mEmb_one, Matrix.mul_one]
end GlobalTheory.Amp.Iwa
