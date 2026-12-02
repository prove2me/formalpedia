-- Prove2me | solution 1 for QuantumChannel.ampPlainEquiv_symm_apply_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:46.093166+00:00
-- url     : https://prove2.me/submissions/999f8ef5-ac9d-4eac-bfc4-7c9212c94fce

import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore

set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    (k : ℕ) (ℋ : Type*) [Qudit ℋ]
    (N : CStarMatrix (Fin k) (Fin k) (L ℋ))
    (i j : Fin k) (x : ℋ) :
    ampPlainEquiv k ℋ ((ampCStarEquiv k ℋ).symm N) i j x = N i j x := by
  have h : ampPlainEquiv k ℋ ((ampCStarEquiv k ℋ).symm N) =
      CStarMatrix.ofMatrixStarAlgEquiv.symm N := by
    change (ampMatrixStarAlgEquiv k ℋ)
      ((ampMatrixStarAlgEquiv k ℋ).symm (CStarMatrix.ofMatrixStarAlgEquiv.symm N)) = _
    exact (ampMatrixStarAlgEquiv k ℋ).apply_symm_apply _
  rw [h]
  rfl
end QuantumChannel
