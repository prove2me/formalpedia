-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.trace_rpow_sub_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:45:16.525152+00:00
-- url     : https://prove2.me/submissions/5092d32b-4c46-4683-b9c2-b50aa56890d0

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Theorems.hex_c3.hex_59.Thm_CFC_continuous_rpow_exponent
import Theorems.hex_1b.hex_7a.Thm_CFC_hasDerivAt_rpow_exponent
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
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {K : B ℋ} (hK : IsStrictlyPositive K) (α : ℝ) :
    (Tr ((CFC.rpow K α - CFC.rpow K 1 : B ℋ) : L ℋ)).re =
      ∫ s in (1:ℝ)..α,
        (Tr ((CFC.rpow K s * CFC.log K : B ℋ) : L ℋ)).re := by
  have hcont : Continuous (fun s : ℝ => CFC.rpow K s * CFC.log K) :=
    (CFC.continuous_rpow_exponent hK).mul continuous_const
  have hop : (∫ s in (1:ℝ)..α, CFC.rpow K s * CFC.log K)
      = CFC.rpow K α - CFC.rpow K 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s _; exact CFC.hasDerivAt_rpow_exponent hK s
    · exact hcont.intervalIntegrable _ _
  rw [← hop]
  have hii : IntervalIntegrable (fun s : ℝ => CFC.rpow K s * CFC.log K) volume 1 α :=
    hcont.intervalIntegrable 1 α
  have hcomm := (reTraceMulLeft (1 : B ℋ)).toContinuousLinearMap.intervalIntegral_comp_comm hii
  have key : ∀ X : B ℋ,
      (reTraceMulLeft (1 : B ℋ)).toContinuousLinearMap X =
        (Tr (X : L ℋ)).re := by
    intro X; simp [reTraceMulLeft]
  calc (Tr (((∫ s in (1:ℝ)..α, CFC.rpow K s * CFC.log K) : B ℋ) : L ℋ)).re
      = (reTraceMulLeft (1 : B ℋ)).toContinuousLinearMap
          (∫ s in (1:ℝ)..α, CFC.rpow K s * CFC.log K) := (key _).symm
    _ = ∫ s in (1:ℝ)..α,
          (reTraceMulLeft (1 : B ℋ)).toContinuousLinearMap
            (CFC.rpow K s * CFC.log K) := hcomm.symm
    _ = ∫ s in (1:ℝ)..α,
        (Tr ((CFC.rpow K s * CFC.log K : B ℋ) : L ℋ)).re := by simp_rw [key]
end SandwichedRenyiRelativeEntropy
