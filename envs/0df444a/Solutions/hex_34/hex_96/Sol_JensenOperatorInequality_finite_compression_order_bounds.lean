-- Prove2me | solution 1 for JensenOperatorInequality.finite_compression_order_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:56.949349+00:00
-- url     : https://prove2.me/submissions/afd86454-fdd5-4adc-b43f-6bd9161d7a8a

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Definitions.hex_19.hex_83.Def_Quantum_TraceInequality_CompressionInequality_ContractionInstances
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
import Definitions.hex_70.hex_45.Def_Quantum_TraceInequality_JensenOperatorInequalityInterval
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_b2.hex_37.Thm_HansenPedersen_ConvexityCharacterization_unitaryConjStarAlgHom_apply
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.unitaryConjStarAlgHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace JensenOperatorInequality
theorem _root_.solution {ι : Type v} [Fintype ι]
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (A X : ι → ℋ →L[ℂ] ℋ)
    (hlo : ∀ i, algebraMap ℝ (ℋ →L[ℂ] ℋ) a ≤ A i)
    (hhi : ∀ i, A i ≤ algebraMap ℝ (ℋ →L[ℂ] ℋ) b)
    (hX : ∑ i, star (X i) * X i ≤ 1) :
    algebraMap ℝ (ℋ →L[ℂ] ℋ) a ≤ ∑ i, star (X i) * A i * X i ∧
      ∑ i, star (X i) * A i * X i ≤ algebraMap ℝ (ℋ →L[ℂ] ℋ) b := by
  constructor
  · calc
      algebraMap ℝ (ℋ →L[ℂ] ℋ) a = a • (1 : ℋ →L[ℂ] ℋ) :=
        Algebra.algebraMap_eq_smul_one a
      _ ≤ a • (∑ i, star (X i) * X i) := smul_le_smul_of_nonpos_left hX ha
      _ = ∑ i, a • (star (X i) * X i) := Finset.smul_sum
      _ ≤ ∑ i, star (X i) * A i * X i := by
        apply Finset.sum_le_sum
        intro i _
        simpa [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
          using star_left_conjugate_le_conjugate (hlo i) (X i)
  · calc
      ∑ i, star (X i) * A i * X i ≤ ∑ i, b • (star (X i) * X i) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
          using star_left_conjugate_le_conjugate (hhi i) (X i)
      _ = b • (∑ i, star (X i) * X i) := Finset.smul_sum.symm
      _ ≤ b • (1 : ℋ →L[ℂ] ℋ) := smul_le_smul_of_nonneg_left hX hb
      _ = algebraMap ℝ (ℋ →L[ℂ] ℋ) b := (Algebra.algebraMap_eq_smul_one b).symm
end JensenOperatorInequality
