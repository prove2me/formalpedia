-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.log_apply_eq_zero_of_mem_ker
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:48:22.768158+00:00
-- url     : https://prove2.me/submissions/9f1bae78-e41c-48b2-91bd-ec3c21801804

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Theorems.hex_54.hex_32.Thm_CFCTransport_cfc_log_toCLM
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_bc.hex_7c.Thm_TensorCFC_cfc_real_apply_eigenvector
import Theorems.hex_7c.hex_8d.Thm_TensorCFC_mem_spectrum_real_of_eigenvector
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
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {A : L H} (hA : 0 ≤ A) {x : H}
    (hx : x ∈ LinearMap.ker A) : CFC.log A x = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have he : A.toContinuousLinearMap x = ((0 : ℝ) : ℂ) • x := by
    simpa using hx
  have hh := TensorCFC.cfc_real_apply_eigenvector
    (show IsSelfAdjoint A.toContinuousLinearMap from IsSelfAdjoint.of_nonneg hA)
    Real.log he (TensorCFC.mem_spectrum_real_of_eigenvector hx0 he)
  change (CFC.log A).toContinuousLinearMap x = 0
  rw [CFCTransport.cfc_log_toCLM]
  unfold CFC.log
  simpa only [Real.log_zero, Complex.ofReal_zero, zero_smul] using hh
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
