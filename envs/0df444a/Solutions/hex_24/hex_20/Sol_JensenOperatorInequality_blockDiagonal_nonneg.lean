-- Prove2me | solution 1 for JensenOperatorInequality.blockDiagonal_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:48:10.640588+00:00
-- url     : https://prove2.me/submissions/aeacbf2f-ae42-415e-8af4-e07845b884f1

import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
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
omit [CompleteSpace ℋ] [Nontrivial ℋ]
namespace JensenOperatorInequality
theorem _root_.solution {A B : QuantumState.B ℋ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ blockDiagonal A B := by
  have hApos : A.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive A).mp hA
  have hBpos : B.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive B).mp hB
  refine (ContinuousLinearMap.nonneg_iff_isPositive _).mpr ?_
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro z
  have hAz := (ContinuousLinearMap.isPositive_iff_complex A).mp hApos (hsumProj ℋ 0 z)
  have hBz := (ContinuousLinearMap.isPositive_iff_complex B).mp hBpos (hsumProj ℋ 1 z)
  have hz0 :
      inner ℂ ((hsumIncl ℋ 0) (A (hsumProj ℋ 0 z))) z =
        inner ℂ (A (hsumProj ℋ 0 z)) (hsumProj ℋ 0 z) := by
    simp [hsumProj, hsumIncl, hsumEquiv, PiLp.inner_apply]
  have hz1 :
      inner ℂ ((hsumIncl ℋ 1) (B (hsumProj ℋ 1 z))) z =
        inner ℂ (B (hsumProj ℋ 1 z)) (hsumProj ℋ 1 z) := by
    simp [hsumProj, hsumIncl, hsumEquiv, PiLp.inner_apply]
  constructor
  · dsimp [blockDiagonal]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
    rw [inner_add_left, hz0, hz1]
    calc
      ↑(RCLike.re
          (inner ℂ (A (hsumProj ℋ 0 z)) (hsumProj ℋ 0 z) +
            inner ℂ (B (hsumProj ℋ 1 z)) (hsumProj ℋ 1 z))) =
          ↑(RCLike.re (inner ℂ (A (hsumProj ℋ 0 z)) (hsumProj ℋ 0 z)) +
            RCLike.re (inner ℂ (B (hsumProj ℋ 1 z)) (hsumProj ℋ 1 z))) := by
            simp
      _ = inner ℂ (A (hsumProj ℋ 0 z)) (hsumProj ℋ 0 z) +
          inner ℂ (B (hsumProj ℋ 1 z)) (hsumProj ℋ 1 z) := by
            have hsumre :
                (↑(RCLike.re (inner ℂ (A (hsumProj ℋ 0 z)) (hsumProj ℋ 0 z)) +
                    RCLike.re (inner ℂ (B (hsumProj ℋ 1 z)) (hsumProj ℋ 1 z))) : ℂ) =
                  ((RCLike.re (inner ℂ (A (hsumProj ℋ 0 z)) (hsumProj ℋ 0 z)) : ℂ) +
                    (RCLike.re (inner ℂ (B (hsumProj ℋ 1 z)) (hsumProj ℋ 1 z)) : ℂ)) := by
                  simp
            rw [hsumre, hAz.1, hBz.1]
  · dsimp [blockDiagonal]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
    rw [inner_add_left, hz0, hz1]
    exact add_nonneg hAz.2 hBz.2
end JensenOperatorInequality
