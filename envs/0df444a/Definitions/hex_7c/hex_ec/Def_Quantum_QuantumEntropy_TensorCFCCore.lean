-- Prove2me | Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
-- name    : Quantum_QuantumEntropy_TensorCFCCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:40:30.619326+00:00
-- url     : https://prove2.me/theorems/7cecbdce-119e-5e5c-8b64-40bdde32dfd2
-- title:
--   Tensor CFCCore
-- statement:
--   Definitions and structural lemmas for Tensor CFCCore, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
namespace TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
instance instIsScalarTower₁ : IsScalarTower ℝ≥0 ℂ (B ℋ₁) :=
  ⟨fun r s a => smul_assoc (r : ℂ) s a⟩
instance instIsScalarTower₂ : IsScalarTower ℝ≥0 ℂ (B ℋ₂) :=
  ⟨fun r s a => smul_assoc (r : ℂ) s a⟩
instance instIsScalarTowerTensor :
    IsScalarTower ℝ≥0 ℂ (B (ℋ₁ ⊗[ℂ] ℋ₂)) :=
  ⟨fun r s a => smul_assoc (r : ℂ) s a⟩
noncomputable def rTensorStarAlgHom : L ℋ₁ →⋆ₐ[ℂ] L (ℋ₁ ⊗[ℂ] ℋ₂) where
  toFun f := f.rTensor ℋ₂
  map_one' := TensorProduct.ext' fun _ _ => rfl
  map_mul' _ _ := TensorProduct.ext' fun _ _ => by simp
  map_zero' := TensorProduct.ext' fun _ _ => by simp
  map_add' _ _ := TensorProduct.ext' fun _ _ => by simp
  commutes' r := TensorProduct.ext' fun _ _ => by
    simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
  map_star' f := by
    simp only [LinearMap.star_eq_adjoint]
    exact (LinearMap.adjoint_rTensor f).symm
noncomputable def lTensorStarAlgHom : L ℋ₂ →⋆ₐ[ℂ] L (ℋ₁ ⊗[ℂ] ℋ₂) where
  toFun g := g.lTensor ℋ₁
  map_one' := TensorProduct.ext' fun _ _ => rfl
  map_mul' _ _ := TensorProduct.ext' fun _ _ => by simp
  map_zero' := TensorProduct.ext' fun _ _ => by simp
  map_add' _ _ := TensorProduct.ext' fun _ _ => by simp
  commutes' r := TensorProduct.ext' fun _ _ => by
    simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
  map_star' g := by
    simp only [LinearMap.star_eq_adjoint]
    exact (LinearMap.adjoint_lTensor g).symm
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
@[simp] lemma rTensorStarAlgHom_apply (f : L ℋ₁) :
    (rTensorStarAlgHom (ℋ₂ := ℋ₂)) f = f.rTensor ℋ₂ := rfl
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
@[simp] lemma lTensorStarAlgHom_apply (g : L ℋ₂) :
    (lTensorStarAlgHom (ℋ₁ := ℋ₁)) g = g.lTensor ℋ₁ := rfl
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
noncomputable def rTensorContinuousStarAlgHom :
    (ℋ₁ →L[ℂ] ℋ₁) →⋆ₐ[ℂ] ((ℋ₁ ⊗[ℂ] ℋ₂) →L[ℂ] (ℋ₁ ⊗[ℂ] ℋ₂)) where
  toFun A := ((A : L ℋ₁).rTensor ℋ₂).toContinuousLinearMap
  map_one' := by
    change ((1 : L ℋ₁).rTensor ℋ₂).toContinuousLinearMap =
      (1 : L (ℋ₁ ⊗[ℂ] ℋ₂)).toContinuousLinearMap
    congr 1
    exact TensorProduct.ext' fun _ _ => rfl
  map_mul' A B := by
    change (((A : L ℋ₁).comp (B : L ℋ₁)).rTensor ℋ₂).toContinuousLinearMap =
      (((A : L ℋ₁).rTensor ℋ₂).comp
        ((B : L ℋ₁).rTensor ℋ₂)).toContinuousLinearMap
    congr 1
    exact TensorProduct.ext' fun _ _ => by simp
  map_zero' := by
    change ((0 : L ℋ₁).rTensor ℋ₂).toContinuousLinearMap =
      (0 : L (ℋ₁ ⊗[ℂ] ℋ₂)).toContinuousLinearMap
    congr 1
    exact TensorProduct.ext' fun _ _ => by simp
  map_add' A B := by
    change (((A : L ℋ₁) + (B : L ℋ₁)).rTensor ℋ₂).toContinuousLinearMap =
      ((A : L ℋ₁).rTensor ℋ₂ + (B : L ℋ₁).rTensor ℋ₂).toContinuousLinearMap
    congr 1
    exact TensorProduct.ext' fun _ _ => by simp
  commutes' r := by
    change ((algebraMap ℂ (L ℋ₁) r).rTensor ℋ₂).toContinuousLinearMap =
      (algebraMap ℂ (L (ℋ₁ ⊗[ℂ] ℋ₂)) r).toContinuousLinearMap
    congr 1
  map_star' A := by
    change ((LinearMap.adjoint (A : L ℋ₁)).rTensor ℋ₂).toContinuousLinearMap =
      (LinearMap.adjoint ((A : L ℋ₁).rTensor ℋ₂)).toContinuousLinearMap
    exact congrArg LinearMap.toContinuousLinearMap
      (LinearMap.adjoint_rTensor (A : L ℋ₁)).symm
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
noncomputable def lTensorContinuousStarAlgHom :
    (ℋ₂ →L[ℂ] ℋ₂) →⋆ₐ[ℂ] ((ℋ₁ ⊗[ℂ] ℋ₂) →L[ℂ] (ℋ₁ ⊗[ℂ] ℋ₂)) where
  toFun B := ((B : L ℋ₂).lTensor ℋ₁).toContinuousLinearMap
  map_one' := by
    change ((1 : L ℋ₂).lTensor ℋ₁).toContinuousLinearMap =
      (1 : L (ℋ₁ ⊗[ℂ] ℋ₂)).toContinuousLinearMap
    congr 1
    exact TensorProduct.ext' fun _ _ => rfl
  map_mul' A B := by
    change (((A : L ℋ₂).comp (B : L ℋ₂)).lTensor ℋ₁).toContinuousLinearMap =
      (((A : L ℋ₂).lTensor ℋ₁).comp
        ((B : L ℋ₂).lTensor ℋ₁)).toContinuousLinearMap
    congr 1
    exact TensorProduct.ext' fun _ _ => by simp
  map_zero' := by
    change ((0 : L ℋ₂).lTensor ℋ₁).toContinuousLinearMap =
      (0 : L (ℋ₁ ⊗[ℂ] ℋ₂)).toContinuousLinearMap
    congr 1
    exact TensorProduct.ext' fun _ _ => by simp
  map_add' A B := by
    change (((A : L ℋ₂) + (B : L ℋ₂)).lTensor ℋ₁).toContinuousLinearMap =
      ((A : L ℋ₂).lTensor ℋ₁ + (B : L ℋ₂).lTensor ℋ₁).toContinuousLinearMap
    congr 1
    exact TensorProduct.ext' fun _ _ => by simp
  commutes' r := by
    change ((algebraMap ℂ (L ℋ₂) r).lTensor ℋ₁).toContinuousLinearMap =
      (algebraMap ℂ (L (ℋ₁ ⊗[ℂ] ℋ₂)) r).toContinuousLinearMap
    congr 1
    exact TensorProduct.ext' fun _ _ => by
      simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
  map_star' A := by
    change ((LinearMap.adjoint (A : L ℋ₂)).lTensor ℋ₁).toContinuousLinearMap =
      (LinearMap.adjoint ((A : L ℋ₂).lTensor ℋ₁)).toContinuousLinearMap
    exact congrArg LinearMap.toContinuousLinearMap
      (LinearMap.adjoint_lTensor (A : L ℋ₂)).symm
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
lemma map_eq_rTensor_mul_lTensor (f : L ℋ₁) (g : L ℋ₂) :
    (TensorProduct.map f g : L (ℋ₁ ⊗[ℂ] ℋ₂)) =
      rTensorStarAlgHom f * lTensorStarAlgHom g :=
  TensorProduct.ext' fun x y => by
    simp only [rTensorStarAlgHom_apply, lTensorStarAlgHom_apply]
    change TensorProduct.map f g (x ⊗ₜ y) =
      (f.rTensor ℋ₂).comp (g.lTensor ℋ₁) (x ⊗ₜ y)
    simp
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
lemma map_eq_lTensor_mul_rTensor (f : L ℋ₁) (g : L ℋ₂) :
    (TensorProduct.map f g : L (ℋ₁ ⊗[ℂ] ℋ₂)) =
      (lTensorStarAlgHom (ℋ₁ := ℋ₁)) g * (rTensorStarAlgHom (ℋ₂ := ℋ₂)) f :=
  TensorProduct.ext' fun x y => by
    simp only [rTensorStarAlgHom_apply, lTensorStarAlgHom_apply]
    change TensorProduct.map f g (x ⊗ₜ y) =
      (g.lTensor ℋ₁).comp (f.rTensor ℋ₂) (x ⊗ₜ y)
    simp
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
lemma commute_rTensor_lTensor (f : L ℋ₁) (g : L ℋ₂) :
    Commute (rTensorStarAlgHom f) (lTensorStarAlgHom g) := by
  change _ * _ = _ * _
  rw [← map_eq_rTensor_mul_lTensor, ← map_eq_lTensor_mul_rTensor]
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
lemma rTensorStarAlgHom_nonneg (f : L ℋ₁) (hf : 0 ≤ f) :
    0 ≤ (rTensorStarAlgHom (ℋ₂ := ℋ₂)) f := by
  obtain ⟨p, hp, rfl⟩ := (StarOrderedRing.le_iff 0 f).mp hf
  rw [StarOrderedRing.le_iff]
  simp only [zero_add]
  exact ⟨rTensorStarAlgHom p,
    AddSubmonoid.closure_induction
      (fun x ⟨s, hs⟩ => AddSubmonoid.subset_closure
        ⟨rTensorStarAlgHom s, by
          change star (rTensorStarAlgHom s) * rTensorStarAlgHom s = rTensorStarAlgHom x
          rw [← map_star rTensorStarAlgHom, ← map_mul rTensorStarAlgHom]
          exact congr_arg rTensorStarAlgHom hs⟩)
      (by rw [map_zero]; exact AddSubmonoid.zero_mem _)
      (fun x y _ _ hx hy => by rw [map_add]; exact AddSubmonoid.add_mem _ hx hy)
      hp,
    rfl⟩
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
/-- Right tensoring as a star algebra homomorphism is monotone for the operator order. -/
@[gcongr]
lemma rTensorStarAlgHom_le_rTensorStarAlgHom {f g : L ℋ₁} (hfg : f ≤ g) :
    (rTensorStarAlgHom (ℋ₂ := ℋ₂)) f ≤ (rTensorStarAlgHom (ℋ₂ := ℋ₂)) g := by
  exact OrderHomClass.monotone (rTensorStarAlgHom (ℋ₂ := ℋ₂)) hfg
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
lemma lTensorStarAlgHom_nonneg (g : L ℋ₂) (hg : 0 ≤ g) :
    0 ≤ (lTensorStarAlgHom (ℋ₁ := ℋ₁)) g := by
  obtain ⟨p, hp, rfl⟩ := (StarOrderedRing.le_iff 0 g).mp hg
  rw [StarOrderedRing.le_iff]
  simp only [zero_add]
  exact ⟨lTensorStarAlgHom p,
    AddSubmonoid.closure_induction
      (fun x ⟨s, hs⟩ => AddSubmonoid.subset_closure
        ⟨lTensorStarAlgHom s, by
          change star (lTensorStarAlgHom s) * lTensorStarAlgHom s = lTensorStarAlgHom x
          rw [← map_star lTensorStarAlgHom, ← map_mul lTensorStarAlgHom]
          exact congr_arg lTensorStarAlgHom hs⟩)
      (by rw [map_zero]; exact AddSubmonoid.zero_mem _)
      (fun x y _ _ hx hy => by rw [map_add]; exact AddSubmonoid.add_mem _ hx hy)
      hp,
    rfl⟩
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
/-- Left tensoring as a star algebra homomorphism is monotone for the operator order. -/
@[gcongr]
lemma lTensorStarAlgHom_le_lTensorStarAlgHom {f g : L ℋ₂} (hfg : f ≤ g) :
    (lTensorStarAlgHom (ℋ₁ := ℋ₁)) f ≤ (lTensorStarAlgHom (ℋ₁ := ℋ₁)) g := by
  exact OrderHomClass.monotone (lTensorStarAlgHom (ℋ₁ := ℋ₁)) hfg
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
lemma map_nonneg_of_nonneg (A : L ℋ₁) (B : L ℋ₂)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ (TensorProduct.map A B : L (ℋ₁ ⊗[ℂ] ℋ₂)) := by
  letI : ContinuousFunctionalCalculus ℝ (L (ℋ₁ ⊗[ℂ] ℋ₂)) IsSelfAdjoint :=
    (fun (H : Type (max u v)) [Qudit H] =>
      (inferInstance : ContinuousFunctionalCalculus ℝ (L H) IsSelfAdjoint)) (ℋ₁ ⊗[ℂ] ℋ₂)
  letI : NonUnitalContinuousFunctionalCalculus ℝ (ℋ₁ ⊗[ℂ] ℋ₂ →ₗ[ℂ] ℋ₁ ⊗[ℂ] ℋ₂) IsSelfAdjoint :=
    (fun (H : Type (max u v)) [Qudit H] =>
      (inferInstance : NonUnitalContinuousFunctionalCalculus ℝ (L H) IsSelfAdjoint)) (ℋ₁ ⊗[ℂ] ℋ₂)
  letI : NonnegSpectrumClass ℝ (L (ℋ₁ ⊗[ℂ] ℋ₂)) :=
    (fun (H : Type (max u v)) [Qudit H] =>
      (inferInstance : NonnegSpectrumClass ℝ (L H))) (ℋ₁ ⊗[ℂ] ℋ₂)
  have _alg_agree :
      (inferInstance : Algebra ℝ (L (ℋ₁ ⊗[ℂ] ℋ₂))) =
        (@Algebra.complexToReal (L (ℋ₁ ⊗[ℂ] ℋ₂)) _ inferInstance) := rfl
  have _cfc_agree :
      (inferInstance : ContinuousFunctionalCalculus ℝ (L (ℋ₁ ⊗[ℂ] ℋ₂)) IsSelfAdjoint) =
        ((fun (H : Type (max u v)) [Qudit H] =>
          (inferInstance : ContinuousFunctionalCalculus ℝ (L H) IsSelfAdjoint)) (ℋ₁ ⊗[ℂ] ℋ₂)) := rfl
  rw [map_eq_rTensor_mul_lTensor]
  exact Commute.mul_nonneg
    (rTensorStarAlgHom_nonneg A hA)
    (lTensorStarAlgHom_nonneg B hB)
    (commute_rTensor_lTensor A B)
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
/-- Tensoring on the right, bundled as a linear map in the left operator. -/
def tensorMapLeftₗ (B : L ℋ₂) : L ℋ₁ →ₗ[ℂ] L (ℋ₁ ⊗[ℂ] ℋ₂) where
  toFun A := TensorProduct.map A B
  map_add' A C := by
    ext x y
    simp [add_tmul]
  map_smul' c A := by
    ext x y
    simp [TensorProduct.smul_tmul']
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
/-- Tensor product maps are monotone in the left factor when the right factor is nonnegative. -/
@[gcongr]
lemma tensorProduct_map_le_map_left
    {A C : L ℋ₁} (B : L ℋ₂) (hB : 0 ≤ B) (hAC : A ≤ C) :
    tensorMapLeftₗ B A ≤ tensorMapLeftₗ B C := by
  have hpos : 0 ≤ tensorMapLeftₗ B (C - A) :=
    map_nonneg_of_nonneg (C - A) B (sub_nonneg.mpr hAC) hB
  rw [map_sub] at hpos
  exact sub_nonneg.mp hpos
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
/-- Tensoring on the left, bundled as a linear map in the right operator. -/
def tensorMapRightₗ (A : L ℋ₁) : L ℋ₂ →ₗ[ℂ] L (ℋ₁ ⊗[ℂ] ℋ₂) where
  toFun B := TensorProduct.map A B
  map_add' B D := by
    ext x y
    simp [tmul_add]
  map_smul' c B := by
    ext x y
    simp [TensorProduct.tmul_smul]
end TensorCFC
namespace TensorCFC
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end TensorCFC
namespace TensorCFC
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end TensorCFC
namespace TensorCFC
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end TensorCFC
namespace TensorCFC
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end TensorCFC
namespace TensorCFC
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end TensorCFC
namespace TensorCFC
section LinearMaps
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
theorem tensorCFCInst :
    ContinuousFunctionalCalculus ℝ (L (ℋ₁ ⊗[ℂ] ℋ₂)) IsSelfAdjoint :=
  (fun (H : Type (max u v)) [Qudit H] =>
    (inferInstance : ContinuousFunctionalCalculus ℝ (L H) IsSelfAdjoint)) (ℋ₁ ⊗[ℂ] ℋ₂)
theorem tensorNSCInst :
    NonnegSpectrumClass ℝ (L (ℋ₁ ⊗[ℂ] ℋ₂)) :=
  (fun (H : Type (max u v)) [Qudit H] =>
    (inferInstance : NonnegSpectrumClass ℝ (L H))) (ℋ₁ ⊗[ℂ] ℋ₂)
attribute [local instance] tensorCFCInst tensorNSCInst
end LinearMaps
end TensorCFC


