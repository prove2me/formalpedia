-- Prove2me | solution 1 for TensorCFC.isUnit_lTensor_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:06.538601+00:00
-- url     : https://prove2.me/submissions/3c26171e-69f5-4db8-9b61-5f7f422d47cf

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
section
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
namespace TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
private lemma injective_lTensor_of_injective (B : L ℋ₂) (hB : Function.Injective B) :
    Function.Injective (B.lTensor ℋ₁) :=
  Module.Flat.lTensor_preserves_injective_linearMap B hB
omit [Nontrivial ℋ₂] in
private lemma injective_of_injective_lTensor (B : L ℋ₂) (hB : Function.Injective (B.lTensor ℋ₁)) :
    Function.Injective B := by
  intro v₁ v₂ hv
  have 𝒞 := Module.Free.chooseBasis ℂ ℋ₁
  haveI : Nonempty (Module.Free.ChooseBasisIndex ℂ ℋ₁) :=
    Fintype.card_pos_iff.mp (by
      have := Module.finrank_pos (R := ℂ) (M := ℋ₁)
      rwa [Module.finrank_eq_card_chooseBasisIndex] at this)
  obtain ⟨i₀⟩ := ‹Nonempty (Module.Free.ChooseBasisIndex ℂ ℋ₁)›
  have h : B.lTensor ℋ₁ (𝒞 i₀ ⊗ₜ v₁) = B.lTensor ℋ₁ (𝒞 i₀ ⊗ₜ v₂) := by
    simp [LinearMap.lTensor_tmul, hv]
  have hinj := hB h
  have key := congr_arg (fun x => (TensorProduct.equivFinsuppOfBasisLeft (N := ℋ₂) 𝒞 x) i₀) hinj
  simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply] at key
  simp only [𝒞.repr_self, Finsupp.single_eq_same, one_smul] at key
  exact key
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
attribute [local instance] tensorCFCInst tensorNSCInst
end LinearMaps
end TensorCFC
end

set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₂]
namespace TensorCFC
theorem _root_.solution (B : L ℋ₂) :
    IsUnit (B.lTensor ℋ₁) ↔ IsUnit B := by
  simp only [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  exact ⟨injective_of_injective_lTensor B, injective_lTensor_of_injective B⟩
end TensorCFC
