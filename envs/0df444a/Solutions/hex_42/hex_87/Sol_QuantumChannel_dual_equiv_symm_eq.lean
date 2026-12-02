-- Prove2me | solution 1 for QuantumChannel.dual_equiv_symm_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:46:10.763439+00:00
-- url     : https://prove2.me/submissions/01ec5b86-84fc-4b44-8c32-25999a6d35fd

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Theorems.hex_4c.hex_8a.Thm_QuantumChannel_comp_dual_equiv_symm_eq

set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution (b : Module.Basis ι ℂ ℋ₂)
  : (b.toDualEquiv.symm : Module.Dual ℂ ℋ₂ →ₗ[ℂ] ℋ₂)
    = ((Module.evalEquiv ℂ ℋ₂).symm :
        Module.Dual ℂ (Module.Dual ℂ ℋ₂) →ₗ[ℂ] ℋ₂) ∘ₗ
      (b.toDualEquiv.symm : Module.Dual ℂ ℋ₂ →ₗ[ℂ] ℋ₂).dualMap := by
  let := comp_dual_equiv_symm_eq b (I ℋ₂)
  simp only [LinearMap.id_comp, l_transpose, LinearMap.dualMap_id, LinearEquiv.comp_coe,
    LinearEquiv.self_trans_symm,
    LinearEquiv.refl_toLinearMap] at this
  exact this
end QuantumChannel
