-- Prove2me | solution 1 for JensenOperatorInequality.blockOp_mul_blockDiagonal_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:52:23.698717+00:00
-- url     : https://prove2.me/submissions/0ae65c3d-b976-4490-b61a-1cb4c7a0b84d

import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_22.hex_d0.Thm_JensenOperatorInequality_blockDiagonal_le_blockDiagonal
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_e5.hex_01.Thm_JensenOperatorInequality_blockDiagonal_eq_blockOp
import Theorems.hex_54.hex_d0.Thm_JensenOperatorInequality_blockOp_mul
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local gcongr] JensenOperatorInequality.blockDiagonal_le_blockDiagonal
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.blockOp_star

set_option autoImplicit true
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_46
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_47
omit [CompleteSpace ℋ] [Nontrivial ℋ]
namespace JensenOperatorInequality
theorem _root_.solution
    (P00 P01 P10 P11 A Q00 Q01 Q10 Q11 : QuantumState.B ℋ) :
    blockOp (ℋ := ℋ) P00 P01 P10 P11 * blockDiagonal (ℋ := ℋ) 0 A *
        blockOp (ℋ := ℋ) Q00 Q01 Q10 Q11 =
      blockOp (ℋ := ℋ)
        (P01 * A * Q10)
        (P01 * A * Q11)
        (P11 * A * Q10)
        (P11 * A * Q11) := by
  rw [blockDiagonal_eq_blockOp, blockOp_mul, blockOp_mul]
  simp [mul_assoc, add_comm]
end JensenOperatorInequality
