-- Prove2me | solution 1 for TensorCFC.rpow_rTensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:11.751188+00:00
-- url     : https://prove2.me/submissions/0d6a972c-e1c0-4af4-9b72-38f854bdd4d2

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Theorems.hex_4b.hex_51.Thm_TensorCFC_rpow_tensorProduct

set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
attribute [local instance] tensorCFCInst tensorNSCInst
namespace TensorCFC
theorem _root_.solution (A : L ℋ₁) (p : ℝ) (hA : 0 ≤ A) :
    CFC.rpow (rTensorStarAlgHom (ℋ₂ := ℋ₂) A) p =
      rTensorStarAlgHom (CFC.rpow A p) := by
  have h := rpow_tensorProduct (ℋ₂ := ℋ₂) A 1 p hA zero_le_one
  have hone : CFC.rpow (1 : L ℋ₂) p = 1 := by rw [CFC.rpow_eq_pow, CFC.one_rpow]
  rw [hone] at h
  exact h
end TensorCFC
