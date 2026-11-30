-- Prove2me | solution 1 for GlobalTheory.SmoothForms.Reduce.exists_unitary_to_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:35:08.424632+00:00
-- url     : https://prove2.me/submissions/acddf9b5-4c16-47eb-80e7-bc5f6cf2ff4b

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_2c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBound
import Theorems.hex_8a.hex_b3.Thm_GlobalTheory_SmoothForms_Reduce_house_mul_mul_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_7b.hex_d5.Thm_GlobalTheory_SmoothForms_house_star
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.Reduce
namespace GlobalTheory.SmoothForms.Reduce
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (n : ℕ) (G : Matrix (Fin n) (Fin n) E) (S : Set E) (ι : Type) (P : ι → Matrix (Fin n) (Fin n) E) (δ : ι → Fin n → E) (b : ι → ℝ), S.Finite → (0 : E) ∉ S → (∀ t i, δ t i ∈ S) → (∀ t, (P t)ᵀ * G * (P t).map star = Matrix.diagonal (δ t)) → (∀ t i j, NumberField.house (P t i j) ≤ b t) → ∃ (T : Set (GL (Fin n) E)) (C : ℝ), T.Finite ∧ 0 ≤ C ∧ ∀ t, ∃ (γ : GL (Fin n) E), ∃ Q ∈ T, ((γ⁻¹ * Q : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = P t ∧ (γ : Matrix (Fin n) (Fin n) E)ᵀ * G * (γ : Matrix (Fin n) (Fin n) E).map star = G ∧ ∀ i j, NumberField.house ((γ : Matrix (Fin n) (Fin n) E) i j) ≤ C * b t ∧ NumberField.house (((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j) ≤ C * b t := by
  intro E _ _ _ n G S ι P δ b hS hS0 hδ hP hb
  have hD : ∀ t, (Matrix.diagonal (δ t)).det ≠ 0 := fun t => by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ h => hS0 (h ▸ hδ t i)
  have hdet : ∀ t, (P t).det ≠ 0 := fun t h => hD t (by
    rw [← hP t, det_mul, det_mul, det_transpose, h, zero_mul, zero_mul])
  let U : ι → GL (Fin n) E := fun t => Matrix.GeneralLinearGroup.mkOfDetNeZero (P t) (hdet t)
  have hU : ∀ t, (U t : Matrix (Fin n) (Fin n) E) = P t := fun _ => rfl
  have hinv : ∀ t, (((U t)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      (Matrix.diagonal (δ t))⁻¹ * ((P t).map star)ᵀ * Gᵀ := fun t => by
    have h1 := congrArg Matrix.transpose (hP t)
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at h1
    rw [Matrix.coe_units_inv, hU]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.nonsing_inv_mul _ (hD t).isUnit]
  have hfin : (Set.range δ).Finite := (Set.Finite.pi' fun _ : Fin n => hS).subset (by
    rintro _ ⟨t, rfl⟩; exact hδ t)
  haveI := hfin.fintype
  choose s hs using fun u : Set.range δ => u.2
  choose C₁ hC₁ h₁ using fun u : Set.range δ => house_mul_mul_le (P (s u) * (Matrix.diagonal u.1)⁻¹) Gᵀ
  choose C₂ hC₂ h₂ using fun u : Set.range δ =>
    house_mul_mul_le 1 (((U (s u))⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
  refine ⟨Set.range fun u => U (s u), ∑ u, (C₁ u + C₂ u), Set.finite_range _,
    Finset.sum_nonneg fun u _ => add_nonneg (hC₁ u) (hC₂ u), fun t => ?_⟩
  let u : Set.range δ := ⟨δ t, t, rfl⟩
  have hle : C₁ u + C₂ u ≤ ∑ u, (C₁ u + C₂ u) :=
    Finset.single_le_sum (f := fun u => C₁ u + C₂ u) (fun u _ => add_nonneg (hC₁ u) (hC₂ u)) (Finset.mem_univ u)
  refine ⟨U (s u) * (U t)⁻¹, _, ⟨u, rfl⟩, by simp [hU], ?_, fun i j => ?_⟩
  · have h1 : (P (s u))ᵀ * G * (P (s u)).map star = (P t)ᵀ * G * (P t).map star := by
      rw [hP, hP, hs u]
    have h2 : P t * (((U t)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = 1 := (U t).mul_inv
    have h3 : ∀ A B : Matrix (Fin n) (Fin n) E, (A * B).map star = A.map star * B.map star :=
      fun A B => Matrix.map_mul (f := starRingEnd E)
    rw [Units.val_mul, hU]
    generalize (((U t)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = Y at h2 ⊢
    calc (P (s u) * Y)ᵀ * G * (P (s u) * Y).map star = Yᵀ * ((P (s u))ᵀ * G * (P (s u)).map star) * Y.map star := by
          simp only [transpose_mul, h3, Matrix.mul_assoc]
      _ = (P t * Y)ᵀ * G * (P t * Y).map star := by
          rw [h1]; simp only [transpose_mul, h3, Matrix.mul_assoc]
      _ = G := by rw [h2, Matrix.map_one _ (star_zero _) (star_one _)]; simp
  · have hb0 : 0 ≤ b t := (house_nonneg _).trans (hb t i j)
    constructor
    · have := h₁ u ((P t).map star)ᵀ (b t) (fun i j => (house_star _).trans_le (hb t j i)) i j
      rw [Units.val_mul, hU, hinv, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith [hC₂ u]) hb0)
    · have := h₂ u (P t) (b t) (hb t) i j
      rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, hU]
      rw [Matrix.one_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith [hC₁ u]) hb0)
end GlobalTheory.SmoothForms.Reduce
