-- Prove2me | solution 1 for GlobalTheory.LeviAlgebra.finrank_real_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:19:16.527209+00:00
-- url     : https://prove2.me/submissions/7a1ea255-1e1f-4623-9d6e-2f204f796879

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLevi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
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
open scoped ComplexOrder
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.LeviAlgebra
variable {n : ℕ}
namespace GlobalTheory.LeviAlgebra
theorem _root_.solution (ε : Fin n → Bool) (C : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hC : ∀ X ∈ C, Formalism.REAL.Jm ε * Xᴴ * Formalism.REAL.Jm ε ∈ C) (G : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hG : ∀ X, X ∈ G ↔ X ∈ C ∧ Formalism.REAL.inG ε X) : Module.finrank ℝ G = Module.finrank ℂ C := by
  set J := Formalism.REAL.Jm ε with hJ
  have hJJ : J * J = 1 := Formalism.REAL.Jm_mul_self ε
  have hJH : Jᴴ = J := Formalism.REAL.Jm_conjTranspose ε
  have hJJ' : ∀ X : Matrix (Fin n) (Fin n) ℂ, J * (J * X) = X := fun X => by rw [← mul_assoc, hJJ, one_mul]
  let φ : (G × G) →ₗ[ℝ] C :=
    { toFun := fun p => ⟨(p.1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (p.2 : Matrix (Fin n) (Fin n) ℂ),
        C.add_mem ((hG _).1 p.1.2).1 (C.smul_mem _ ((hG _).1 p.2.2).1)⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, smul_add]
        abel
      map_smul' := by
        intro r p
        apply Subtype.ext
        simp [smul_comm r Complex.I] }
  have hφ : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨X, Y⟩ h
      have h0 : (X : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ) = 0 :=
        congrArg Subtype.val h
      have hX : (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * J + J * X = 0 := ((hG _).1 X.2).2
      have hY : (Y : Matrix (Fin n) (Fin n) ℂ)ᴴ * J + J * Y = 0 := ((hG _).1 Y.2).2
      have h1 : (X : Matrix (Fin n) (Fin n) ℂ) = -(Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)) :=
        eq_neg_of_add_eq_zero_left h0
      have hY' : (Y : Matrix (Fin n) (Fin n) ℂ)ᴴ * J = -(J * Y) := eq_neg_of_add_eq_zero_left hY
      have h2 : (-(2 * Complex.I)) • (J * (Y : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
        rw [← hX, h1]
        simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, Matrix.neg_mul, Matrix.smul_mul,
          Matrix.mul_neg, Matrix.mul_smul, hY', Complex.star_def, Complex.conj_I]
        module
      have h3 : J * (Y : Matrix (Fin n) (Fin n) ℂ) = 0 := by
        simpa using h2
      have h4 : (Y : Matrix (Fin n) (Fin n) ℂ) = 0 := by rw [← hJJ' Y, h3, mul_zero]
      have h5 : (X : Matrix (Fin n) (Fin n) ℂ) = 0 := by rw [h1, h4]; simp
      exact Prod.ext (Subtype.ext h5) (Subtype.ext h4)
    · rintro ⟨Z, hZ⟩
      refine ⟨(⟨(1 / 2 : ℂ) • (Z - J * Zᴴ * J), (hG _).2 ⟨C.smul_mem _ (C.sub_mem hZ (hC Z hZ)), ?_⟩⟩,
        ⟨(-Complex.I / 2) • (Z + J * Zᴴ * J), (hG _).2 ⟨C.smul_mem _ (C.add_mem hZ (hC Z hZ)), ?_⟩⟩), ?_⟩
      · unfold Formalism.REAL.inG
        rw [← hJ]
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hJH,
          Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub,
          mul_assoc, hJJ, hJJ', mul_one]
        simp
        module
      · unfold Formalism.REAL.inG
        rw [← hJ]
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hJH,
          Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
          mul_assoc, hJJ, hJJ', mul_one]
        simp
        module
      · apply Subtype.ext
        change (1 / 2 : ℂ) • (Z - J * Zᴴ * J) + Complex.I • ((-Complex.I / 2) • (Z + J * Zᴴ * J)) = Z
        rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
          rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]]
        module
  have h1 := (LinearEquiv.ofBijective φ hφ).finrank_eq
  rw [Module.finrank_prod, finrank_real_of_complex] at h1
  omega
end GlobalTheory.LeviAlgebra
