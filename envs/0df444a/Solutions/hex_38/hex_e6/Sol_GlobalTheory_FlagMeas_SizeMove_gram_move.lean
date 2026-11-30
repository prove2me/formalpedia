-- Prove2me | solution 1 for GlobalTheory.FlagMeas.SizeMove.gram_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:57:19.949701+00:00
-- url     : https://prove2.me/submissions/fd06a158-ca01-4ad4-97d1-037566b2fc1b

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SizeMove
variable {n : ℕ}
namespace GlobalTheory.FlagMeas.SizeMove
theorem _root_.solution {r : ℕ} (c : Fin r → Fin n → ℂ) (hc : LinearIndependent ℂ c)
    (g k : Matrix (Fin n) (Fin n) ℂ) (hg : IsUnit g.det) (hk : kᴴ * k = 1)
    (hW : ∀ y ∈ Submodule.span ℂ (Set.range c), g *ᵥ y ∈ Submodule.span ℂ (Set.range c)) :
    ‖(Matrix.of fun a b => star ((g * k)⁻¹ *ᵥ c a) ⬝ᵥ ((g * k)⁻¹ *ᵥ c b)).det‖ *
        detOn g (Submodule.span ℂ (Set.range c)) ^ 2 =
      ‖(Matrix.of fun a b => star (c a) ⬝ᵥ c b).det‖ := by
  set W := Submodule.span ℂ (Set.range c) with hWdef
  have hW' : ∀ y ∈ W, Matrix.toLin' g y ∈ W := fun y hy => by
    rw [Matrix.toLin'_apply]; exact hW y hy
  set f := (Matrix.toLin' g).restrict hW' with hf
  set b := Module.Basis.span hc with hb
  set A := LinearMap.toMatrix b b f with hA
  have hdetA : LinearMap.det f = A.det := (LinearMap.det_toMatrix b f).symm
  have hdetOn : detOn g W = ‖A.det‖ := by
    unfold detOn; rw [dif_pos hW', hdetA]
  set C : Matrix (Fin n) (Fin r) ℂ := Matrix.of fun i a => c a i with hC
  have hcol : ∀ a, g *ᵥ c a = ∑ i, A i a • c i := by
    intro a
    have h1 : f (b a) = ∑ i, A i a • b i := by
      rw [hA]; simp only [LinearMap.toMatrix_apply]; exact (b.sum_repr (f (b a))).symm
    have h2 := congrArg Subtype.val h1
    simpa [hf, hb, Module.Basis.span_apply, Matrix.toLin'_apply] using h2
  have hgC : g * C = C * A := by
    ext i a
    have h := congrFun (hcol a) i
    rw [Finset.sum_apply] at h
    simp only [Matrix.mul_apply, hC, Matrix.of_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [h]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hCinj : ∀ z : Fin r → ℂ, C *ᵥ z = 0 → z = 0 := by
    intro z hz
    have h0 : ∑ a, z a • c a = 0 := by
      ext i
      have := congrFun hz i
      simpa [Matrix.mulVec, dotProduct, hC, mul_comm] using this
    exact funext (Fintype.linearIndependent_iff.1 hc z h0)
  have hAdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hz0
    apply hCinj
    have h1 : g *ᵥ (C *ᵥ z) = 0 := by
      rw [Matrix.mulVec_mulVec, hgC, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
    have h3 : C *ᵥ z = g⁻¹ *ᵥ (g *ᵥ (C *ᵥ z)) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec]
    rw [h3, h1, Matrix.mulVec_zero]
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hAdet
  have hginvC : g⁻¹ * C = C * A⁻¹ := by
    calc g⁻¹ * C = g⁻¹ * C * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one]
      _ = g⁻¹ * (C * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = g⁻¹ * (g * C) * A⁻¹ := by rw [hgC]
      _ = C * A⁻¹ := by rw [← Matrix.mul_assoc g⁻¹, Matrix.nonsing_inv_mul _ hg, Matrix.one_mul]
  have hgram : ∀ N : Matrix (Fin n) (Fin n) ℂ,
      (Matrix.of fun a b => star (N *ᵥ c a) ⬝ᵥ (N *ᵥ c b)) = (N * C)ᴴ * (N * C) := by
    intro N; ext a b
    simp [Matrix.mul_apply, hC, dotProduct, Matrix.conjTranspose_apply, Matrix.mulVec]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hkinv : k⁻¹ = kᴴ := Matrix.inv_eq_left_inv hk
  have hk1 : k * kᴴ = 1 := by
    rw [← hkinv]; exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse hk)
  have hG' : (Matrix.of fun a b => star ((g * k)⁻¹ *ᵥ c a) ⬝ᵥ ((g * k)⁻¹ *ᵥ c b)) =
      (A⁻¹)ᴴ * (Cᴴ * C) * A⁻¹ := by
    rw [hgram, Matrix.mul_inv_rev, hkinv, Matrix.mul_assoc, hginvC]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc k, hk1, Matrix.one_mul]
  have hG : (Matrix.of fun a b => star (c a) ⬝ᵥ c b) = Cᴴ * C := by simpa using hgram 1
  rw [hG', hG, hdetOn, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv']
  have hn : ‖A.det‖ ≠ 0 := norm_ne_zero_iff.2 hAdet
  rw [norm_mul, norm_mul, norm_star, norm_inv]
  field_simp
end GlobalTheory.FlagMeas.SizeMove
