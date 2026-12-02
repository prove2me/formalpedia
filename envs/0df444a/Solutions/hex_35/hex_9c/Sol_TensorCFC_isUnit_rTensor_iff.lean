-- Prove2me | solution 1 for TensorCFC.isUnit_rTensor_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:04.73758+00:00
-- url     : https://prove2.me/submissions/561c0e55-c30c-4443-b893-ff40e433bc4f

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
private lemma injective_rTensor_of_injective (B : L ℋ₁) (hB : Function.Injective B) :
    Function.Injective (B.rTensor ℋ₂) :=
  Module.Flat.rTensor_preserves_injective_linearMap B hB
omit [Nontrivial ℋ₁] in
private lemma injective_of_injective_rTensor (B : L ℋ₁) (hB : Function.Injective (B.rTensor ℋ₂)) :
    Function.Injective B := by
  intro v₁ v₂ hv
  have 𝒞 := Module.Free.chooseBasis ℂ ℋ₂
  haveI : Nonempty (Module.Free.ChooseBasisIndex ℂ ℋ₂) :=
    Fintype.card_pos_iff.mp (by
      have := Module.finrank_pos (R := ℂ) (M := ℋ₂)
      rwa [Module.finrank_eq_card_chooseBasisIndex] at this)
  obtain ⟨i₀⟩ := ‹Nonempty (Module.Free.ChooseBasisIndex ℂ ℋ₂)›
  have h : B.rTensor ℋ₂ (v₁ ⊗ₜ 𝒞 i₀) = B.rTensor ℋ₂ (v₂ ⊗ₜ 𝒞 i₀) := by
    simp [LinearMap.rTensor_tmul, hv]
  have hinj := hB h
  have key := congr_arg (TensorProduct.equivFinsuppOfBasisRight (M := ℋ₁) 𝒞) hinj
  simp only [TensorProduct.equivFinsuppOfBasisRight_apply_tmul,
    𝒞.repr_self, Finsupp.mapRange_single, one_smul] at key
  exact Finsupp.single_injective i₀ key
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
omit [Nontrivial ℋ₁]
namespace TensorCFC
theorem _root_.solution (B : L ℋ₁) :
    IsUnit (B.rTensor ℋ₂) ↔ IsUnit B := by
  simp only [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  exact ⟨injective_of_injective_rTensor B, injective_rTensor_of_injective B⟩
end TensorCFC
