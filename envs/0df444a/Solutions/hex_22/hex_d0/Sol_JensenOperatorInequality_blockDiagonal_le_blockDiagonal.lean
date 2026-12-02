-- Prove2me | solution 1 for JensenOperatorInequality.blockDiagonal_le_blockDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:48:55.83931+00:00
-- url     : https://prove2.me/submissions/e03c462f-2447-4daf-9f83-347eb8b1fd63

import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_24.hex_20.Thm_JensenOperatorInequality_blockDiagonal_nonneg
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockDiagonal_one

set_option autoImplicit true
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_46
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_47
omit [Nontrivial ℋ]
namespace JensenOperatorInequality
theorem _root_.solution {A C B D : QuantumState.B ℋ} (hAC : A ≤ C) (hBD : B ≤ D) :
    blockDiagonal (ℋ := ℋ) A B ≤ blockDiagonal (ℋ := ℋ) C D := by
  have hpos : 0 ≤ blockDiagonal (ℋ := ℋ) (C - A) (D - B) :=
    blockDiagonal_nonneg (ℋ := ℋ) (sub_nonneg.mpr hAC) (sub_nonneg.mpr hBD)
  have hsub :
      blockDiagonal (ℋ := ℋ) (C - A) (D - B) =
        blockDiagonal (ℋ := ℋ) C D - blockDiagonal (ℋ := ℋ) A B := by
    ext z i
    fin_cases i <;> simp [blockDiagonal] <;> abel
  rw [hsub] at hpos
  exact sub_nonneg.mp hpos
end JensenOperatorInequality
