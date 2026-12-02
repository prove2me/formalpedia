-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.QuasiJensenSupport.concavity_rightTwirl_quasi_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:36:11.562333+00:00
-- url     : https://prove2.me/submissions/b4bb379d-28d8-447c-b4e1-6ccbb0702523

import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
import Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
import Theorems.hex_95.hex_23.Thm_SandwichedRenyiRelativeEntropy_QuasiJensenSupport_concavity_rightTwirlCLM_symm
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_7e.hex_a2.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_unitary_conj
import Theorems.hex_55.hex_2a.Thm_SandwichedRenyiRelativeEntropy_tensorMap_right_unitary_of_unitary
import Theorems.hex_0c.hex_ab.Thm_TensorCFC_tensorMap_right_star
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
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
open SandwichedRenyiRelativeEntropy.QuasiJensenSupport
attribute [local irreducible] sandwichedQuasi quasiVar
namespace SandwichedRenyiRelativeEntropy.QuasiJensenSupport
theorem _root_.solution
    {𝒦 ℋ_env : Type u} [Qudit 𝒦] [Qudit ℋ_env] [Nontrivial 𝒦] [Nontrivial ℋ_env]
    [Nontrivial (𝒦 ⊗[ℂ] ℋ_env)] (α : ℝ)
    (Xρ Xσ : L (𝒦 ⊗[ℂ] ℋ_env)) (u : unitary (B ℋ_env)) :
    (sandwichedQuasi α
      ((concavityRightTwirlCLM Xρ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))
      ((concavityRightTwirlCLM Xσ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))).re =
      (sandwichedQuasi α Xρ Xσ).re := by
  let uLM := (concavityUnitaryEquiv (ℋ := ℋ_env)).symm u
  set U : unitary (L (𝒦 ⊗[ℂ] ℋ_env)) :=
    ⟨TensorProduct.map (LinearMap.id (M := 𝒦)) ((uLM : unitary (L ℋ_env)) : L ℋ_env),
      tensorMap_right_unitary_of_unitary uLM⟩ with hU_def
  have hUcoe : ((U : unitary (L (𝒦 ⊗[ℂ] ℋ_env))) : L (𝒦 ⊗[ℂ] ℋ_env)) =
      TensorProduct.map (LinearMap.id (M := 𝒦)) ((uLM : unitary (L ℋ_env)) : L ℋ_env) :=
    rfl
  have hgρ_eq : ((concavityRightTwirlCLM Xρ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env)) =
      (U : L (𝒦 ⊗[ℂ] ℋ_env)) * Xρ * (star U : L (𝒦 ⊗[ℂ] ℋ_env)) := by
    change ((concavityRightTwirlCLM Xρ.toContinuousLinearMap u :
      B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env)) = _
    rw [concavity_rightTwirlCLM_symm]
    simp only [uLM, hUcoe, TensorCFC.tensorMap_right_star]
  have hgσ_eq : ((concavityRightTwirlCLM Xσ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env)) =
      (U : L (𝒦 ⊗[ℂ] ℋ_env)) * Xσ * (star U : L (𝒦 ⊗[ℂ] ℋ_env)) := by
    change ((concavityRightTwirlCLM Xσ.toContinuousLinearMap u :
      B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env)) = _
    rw [concavity_rightTwirlCLM_symm]
    simp only [uLM, hUcoe, TensorCFC.tensorMap_right_star]
  rw [hgρ_eq, hgσ_eq, sandwichedQuasi_unitary_conj α Xρ Xσ U]
end SandwichedRenyiRelativeEntropy.QuasiJensenSupport
