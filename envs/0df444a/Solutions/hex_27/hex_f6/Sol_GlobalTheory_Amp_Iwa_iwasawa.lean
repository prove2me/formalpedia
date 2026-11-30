-- Prove2me | solution 1 for GlobalTheory.Amp.Iwa.iwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:40:19.869629+00:00
-- url     : https://prove2.me/submissions/5041971b-e6de-4d49-b2e3-64c4abd68564

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlag
import Theorems.hex_d2.hex_e1.Thm_GlobalTheory_Amp_Iwa_UH_mul
import Theorems.hex_e5.hex_9b.Thm_GlobalTheory_Amp_Iwa_UH_det
import Theorems.hex_5e.hex_a5.Thm_GlobalTheory_Amp_Iwa_UH_inv
import Theorems.hex_17.hex_d3.Thm_GlobalTheory_Amp_Iwa_Hpk_sq
import Theorems.hex_3f.hex_a4.Thm_GlobalTheory_Amp_Iwa_stab
import Theorems.hex_bb.hex_6f.Thm_GlobalTheory_Amp_Iwa_exists_K
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_Amp_Rad_H_ee
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_Amp_Rad_bvec_apply
import Theorems.hex_2c.hex_24.Thm_GlobalTheory_Amp_Rad_eI_inj
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_Amp_Rad_mulVec_bvec
import Theorems.hex_12.hex_47.Thm_GlobalTheory_Amp_UEmb_eI_inj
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
open InnerProductSpace
namespace GlobalTheory.Amp.Iwa
theorem _root_.solution : ∀ (k r : ℕ), ∀ g ∈ GG k r, ∃ n ∈ Nset k r, ∃ a : Fin r → ℝ, (∀ b, 0 < a b) ∧ ∃ m ∈ UH (Hb k), ∃ κ ∈ (GG k r ∩ (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set (Mat k r))), g = n * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m * κ := by
  intro k r g hg
  have hgu := UH_det Hpk_sq hg
  have hgi : g⁻¹ᴴ * Hpk k r * g⁻¹ = Hpk k r := UH_inv Hpk_sq hg
  let c : Fin r → EuclideanSpace ℂ (Fin (2 * r + k + 1)) := fun a => WithLp.toLp 2 (bvec (eI k r a))
  let w : Fin r → EuclideanSpace ℂ (Fin (2 * r + k + 1)) := fun a => WithLp.toLp 2 (g⁻¹ *ᵥ bvec (eI k r a))
  have hc : Orthonormal ℂ c := by
    rw [orthonormal_iff_ite]
    intro a b
    simp [c, EuclideanSpace.inner_eq_star_dotProduct, bvec, Pi.single_apply, eI_inj, eq_comm, Pi.star_single]
  have hgw : ∀ a, Matrix.toEuclideanLin g (w a) = c a := fun a => by
    simp [w, c, Matrix.toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hgu]
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp (Matrix.toEuclideanLin g) (by
    have : (Matrix.toEuclideanLin g) ∘ w = c := funext hgw
    rw [this]; exact hc.linearIndependent)
  have hci : ∀ a b, inner ℂ (c a) (Matrix.toEuclideanLin (Hpk k r) (c b)) = 0 := fun a b => by
    simp [c, EuclideanSpace.inner_eq_star_dotProduct, bvec, Matrix.toEuclideanLin_apply, Pi.star_single, H_ee]
  have hwi : ∀ a b, inner ℂ (w a) (Matrix.toEuclideanLin (Hpk k r) (w b)) = 0 := fun a b => by
    rw [← hci a b]
    simp only [w, c, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
    rw [dotProduct_comm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hgi, dotProduct_comm]
  have hspan : ∀ a, gramSchmidtNormed ℂ w a ∈ Submodule.span ℂ (Set.range w) := fun a => by
    rw [← span_gramSchmidt, ← span_gramSchmidtNormed_range]; exact Submodule.subset_span ⟨a, rfl⟩
  have hui : ∀ a b, inner ℂ (gramSchmidtNormed ℂ w a)
      (Matrix.toEuclideanLin (Hpk k r) (gramSchmidtNormed ℂ w b)) = 0 := by
    intro a b
    obtain ⟨ca, hca⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan a)
    obtain ⟨cb, hcb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan b)
    rw [← hca, ← hcb, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, hwi, mul_zero, mul_zero]
  obtain ⟨κ, hκ, hκu, hκc⟩ := exists_K c _ hc (gramSchmidtNormed_orthonormal hw) hci hui
  have hlow : ∀ (b : Fin r) (i : Fin (2 * r + k + 1)), b.val ≤ i.val →
      ∀ y ∈ Submodule.span ℂ (w '' Set.Iio b), (Matrix.toEuclideanLin g y) i = 0 := by
    intro b i hi y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      have ha' : a.val < b.val := ha
      rw [hgw]
      exact (bvec_apply _ _).trans (if_neg fun h => by rw [h] at hi; simp only [eI] at hi; omega)
    | zero => simp
    | add x y _ _ h1 h2 => rw [map_add, PiLp.add_apply, h1, h2, add_zero]
    | smul t x _ h1 => rw [map_smul, PiLp.smul_apply, h1, smul_zero]
  have hgs : ∀ b, w b - gramSchmidt ℂ w b ∈ Submodule.span ℂ (w '' Set.Iio b) := fun b => by
    rw [← span_gramSchmidt_Iio]
    nth_rewrite 1 [gramSchmidt_def'' ℂ w b]
    rw [add_sub_cancel_left]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, Finset.mem_Iio.1 hi, rfl⟩)
  have hpos : ∀ b, 0 < ‖gramSchmidt ℂ w b‖⁻¹ := fun b => inv_pos.2 (norm_pos_iff.2 (gramSchmidt_ne_zero b hw))
  obtain ⟨n, hn, m, hm, h⟩ := stab (g * κ) (UH_mul hg hκ) (fun b => ‖gramSchmidt ℂ w b‖⁻¹) hpos (by
    intro b i hi
    have h1 := hlow b i hi _ (hgs b)
    rw [map_sub, hgw, PiLp.sub_apply, sub_eq_zero] at h1
    have h2 : (g * κ) i (eI k r b) = (Matrix.toEuclideanLin g (gramSchmidtNormed ℂ w b)) i := by
      rw [← mulVec_bvec (g * κ), ← mulVec_mulVec, Matrix.toEuclideanLin_apply, ← hκc]
    rw [h2, gramSchmidtNormed, map_smul, PiLp.smul_apply, ← h1]
    show _ • bvec (eI k r b) i = _
    rw [bvec_apply]
    split_ifs <;> simp)
  have hκu' : κ * κᴴ = 1 := mul_eq_one_comm.1 hκu
  refine ⟨n, hn, _, hpos, m, hm, κᴴ, ⟨?_, ?_⟩, ?_⟩
  · rw [← Matrix.inv_eq_left_inv hκu]; exact UH_inv Hpk_sq hκ
  · show κᴴ ∈ Matrix.unitaryGroup _ ℂ
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]; exact hκu
  · rw [← h, Matrix.mul_assoc, hκu', Matrix.mul_one]
end GlobalTheory.Amp.Iwa
