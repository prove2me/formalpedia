-- Prove2me | Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
-- name    : Quantum_QuantumEntropy_HaarTwirl
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:56:17.303283+00:00
-- url     : https://prove2.me/theorems/a9ab0d00-9a91-5b89-ad7c-669a3ed3bbf7
-- title:
--   Haar Twirl
-- statement:
--   Definitions and structural lemmas for Haar Twirl, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarTwirl.lean

import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Theorems.hex_7f.hex_73.Thm_HaarUnitaryCLM_continuous_tensorMap_right
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


set_option autoImplicit true
open QuantumState MeasureTheory TensorCFC
open HaarUnitaryCLM
open scoped TensorProduct
namespace HaarUnitaryL
universe u
section Twirl
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
noncomputable def twirl (X : L ℋ) : L ℋ :=
  ((∫ u : unitary (B ℋ),
      (u : B ℋ) * X.toContinuousLinearMap * star (u : B ℋ) ∂(haarUnitary ℋ) :
      B ℋ) : L ℋ)
noncomputable def traceCLM (ℋ : Type u) [Qudit ℋ] :
    (ℋ →L[ℂ] ℋ) →L[ℂ] ℂ :=
  { toFun := fun A => LinearMap.trace ℂ ℋ (A : L ℋ)
    map_add' := fun A B => by simp
    map_smul' := fun (c : ℂ) A => by
      change LinearMap.trace ℂ ℋ (c • (A : L ℋ)) =
        c • LinearMap.trace ℂ ℋ (A : L ℋ)
      exact map_smul (LinearMap.trace ℂ ℋ) c (A : L ℋ)
    cont := LinearMap.continuous_of_finiteDimensional
      { toFun := fun A : ℋ →L[ℂ] ℋ => LinearMap.trace ℂ ℋ (A : L ℋ)
        map_add' := fun A B => by simp
        map_smul' := fun (c : ℂ) A => by
          change LinearMap.trace ℂ ℋ (c • (A : L ℋ)) =
            c • LinearMap.trace ℂ ℋ (A : L ℋ)
          exact map_smul (LinearMap.trace ℂ ℋ) c (A : L ℋ) } }
end Twirl
section TensorInfrastructure
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
lemma tensorMap_eq_mul (A : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂) :
    tensorMap A B =
      rTensorContinuousStarAlgHom (ℋ₂ := ℋ₂) A *
        lTensorContinuousStarAlgHom (ℋ₁ := ℋ₁) B := by
  change (TensorProduct.map (A : L ℋ₁) (B : L ℋ₂)).toContinuousLinearMap =
    ((rTensorStarAlgHom (ℋ₂ := ℋ₂)) (A : L ℋ₁) *
      (lTensorStarAlgHom (ℋ₁ := ℋ₁)) (B : L ℋ₂)).toContinuousLinearMap
  exact congrArg LinearMap.toContinuousLinearMap
    (TensorCFC.map_eq_rTensor_mul_lTensor (A : L ℋ₁) (B : L ℋ₂))
lemma tensorMap_add_left (A₁ A₂ : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂) :
    tensorMap (A₁ + A₂) B = tensorMap A₁ B + tensorMap A₂ B := by
  change (TensorProduct.map ((A₁ : L ℋ₁) + (A₂ : L ℋ₁))
      (B : L ℋ₂)).toContinuousLinearMap =
    (TensorProduct.map (A₁ : L ℋ₁) (B : L ℋ₂) +
      TensorProduct.map (A₂ : L ℋ₁) (B : L ℋ₂)).toContinuousLinearMap
  exact congrArg LinearMap.toContinuousLinearMap
    (TensorProduct.map_add_left (A₁ : L ℋ₁) (A₂ : L ℋ₁) (B : L ℋ₂))
lemma tensorMap_add_right (A : B ℋ₁) (B₁ B₂ : B ℋ₂) :
    tensorMap A (B₁ + B₂) = tensorMap A B₁ + tensorMap A B₂ := by
  change (TensorProduct.map (A : L ℋ₁)
      ((B₁ : L ℋ₂) + (B₂ : L ℋ₂))).toContinuousLinearMap =
    (TensorProduct.map (A : L ℋ₁) (B₁ : L ℋ₂) +
      TensorProduct.map (A : L ℋ₁) (B₂ : L ℋ₂)).toContinuousLinearMap
  exact congrArg LinearMap.toContinuousLinearMap
    (TensorProduct.map_add_right (A : L ℋ₁) (B₁ : L ℋ₂) (B₂ : L ℋ₂))
lemma tensorMap_smul_left (c : ℂ) (A : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂) :
    tensorMap (c • A) B = c • tensorMap A B := by
  rw [tensorMap_eq_mul, tensorMap_eq_mul, map_smul]
  exact smul_mul_assoc c _ _
lemma tensorMap_smul_right (c : ℂ) (A : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂) :
    tensorMap A (c • B) = c • tensorMap A B := by
  rw [tensorMap_eq_mul, tensorMap_eq_mul, map_smul]
  exact mul_smul_comm c _ _
lemma continuous_tensorMap_left (B : ℋ₂ →L[ℂ] ℋ₂) :
    Continuous (fun A : ℋ₁ →L[ℂ] ℋ₁ => tensorMap A B) := by
  simp_rw [tensorMap_eq_mul]
  exact (rTensorContinuousStarAlgHom (ℋ₁ := ℋ₁)
    (ℋ₂ := ℋ₂)).toLinearMap.continuous_of_finiteDimensional.mul continuous_const
lemma continuous_tensorMap_right (A : ℋ₁ →L[ℂ] ℋ₁) :
    Continuous (fun B : ℋ₂ →L[ℂ] ℋ₂ => tensorMap A B) := by
  simp_rw [tensorMap_eq_mul]
  exact continuous_const.mul
    (lTensorContinuousStarAlgHom (ℋ₁ := ℋ₁)
      (ℋ₂ := ℋ₂)).toLinearMap.continuous_of_finiteDimensional
noncomputable def tensorMapRight (B : ℋ₂ →L[ℂ] ℋ₂) :
    (ℋ₁ →L[ℂ] ℋ₁) →L[ℂ] ((ℋ₁ ⊗[ℂ] ℋ₂) →L[ℂ] (ℋ₁ ⊗[ℂ] ℋ₂)) :=
  { toFun := fun A => tensorMap A B
    map_add' := fun A₁ A₂ => tensorMap_add_left A₁ A₂ B
    map_smul' := fun c A => tensorMap_smul_left c A B
    cont := continuous_tensorMap_left B }
noncomputable def tensorMapLeft (A : ℋ₁ →L[ℂ] ℋ₁) :
    (ℋ₂ →L[ℂ] ℋ₂) →L[ℂ] ((ℋ₁ ⊗[ℂ] ℋ₂) →L[ℂ] (ℋ₁ ⊗[ℂ] ℋ₂)) :=
  { toFun := fun B => tensorMap A B
    map_add' := tensorMap_add_right A
    map_smul' := fun c B => tensorMap_smul_right c A B
    cont := continuous_tensorMap_right A }
end TensorInfrastructure
section TwirlLeft
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₁]
noncomputable def twirlLeft (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) : L (ℋ₁ ⊗[ℂ] ℋ₂) :=
  ((∫ u : unitary (B ℋ₁),
      tensorMap (u : B ℋ₁) (1 : B ℋ₂) * X.toContinuousLinearMap *
        tensorMap (star (u : B ℋ₁)) (1 : B ℋ₂)
      ∂(haarUnitary ℋ₁) : B (ℋ₁ ⊗[ℂ] ℋ₂)) : L (ℋ₁ ⊗[ℂ] ℋ₂))
end TwirlLeft
section TwirlRight
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₂]
noncomputable def twirlRight (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) : L (ℋ₁ ⊗[ℂ] ℋ₂) :=
  ((∫ u : unitary (B ℋ₂),
      tensorMap (1 : B ℋ₁) (u : B ℋ₂) * X.toContinuousLinearMap *
        tensorMap (1 : B ℋ₁) (star (u : B ℋ₂))
      ∂(haarUnitary ℋ₂) : B (ℋ₁ ⊗[ℂ] ℋ₂)) : L (ℋ₁ ⊗[ℂ] ℋ₂))
end TwirlRight
end HaarUnitaryL


