-- Prove2me | solution 1 for JensenOperatorInequality.jensenContraction_of_opConvexIciAll
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:54:46.836364+00:00
-- url     : https://prove2.me/submissions/d62fbf26-499a-43e3-9148-e2505ce65c05

import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Definitions.hex_5c.hex_43.Def_Quantum_TraceInequality_JensenOperatorInequalityIImpIV
import Theorems.hex_b9.hex_e4.Thm_JensenOperatorInequality_cfcR_compression_le_of_midpoint
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_42.hex_9a.Thm_JensenOperatorInequality_nontrivial_hsumL
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
set_option linter.style.longLine false
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_29
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_30
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_31
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_34
namespace JensenOperatorInequality
theorem _root_.solution {f : ℝ → ℝ}
    (hf : OperatorConvexIciAllContNonposAtZero.{u} f) :
    JensenContractionCondition (ℋ := ℋ) f := by
  rcases hf with ⟨hconvAll, hcontIci, hf0⟩
  intro A X hA hAs hX
  letI : Nontrivial (HSum ℋ →L[ℂ] HSum ℋ) := nontrivial_hsumL (ℋ := ℋ)
  have hconv₂ : OperatorConvexOn (ℋ := HSum ℋ) (Set.Ici (0 : ℝ)) f :=
    hconvAll (K := HSum ℋ)
  refine cfcR_compression_le_of_midpoint (ℋ := ℋ) hcontIci hf0 ?_ hA hAs hX
  intro B₁ B₂ hB₁ hB₂ hs₁ hs₂
  have hhalf : (1 - (2⁻¹ : ℝ)) = (2⁻¹ : ℝ) := by norm_num
  simpa [hhalf] using
    (hconv₂ (A := B₁) (B := B₂) (t := (1 / 2 : ℝ)) hB₁ hB₂ (by positivity) (by norm_num)
      hs₁ hs₂)
end JensenOperatorInequality
