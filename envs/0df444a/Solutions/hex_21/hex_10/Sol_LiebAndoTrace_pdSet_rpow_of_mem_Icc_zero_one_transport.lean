-- Prove2me | solution 1 for LiebAndoTrace.pdSet_rpow_of_mem_Icc_zero_one_transport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:52:15.632532+00:00
-- url     : https://prove2.me/submissions/78de0b4d-7c29-4c97-8d81-bf4b77cc0669

import Definitions.hex_b2.hex_1b.Def_Quantum_TraceInequality_LiebAndo_HSBridgeCore
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open LiebAndoTrace
universe u
open LownerHeinzTheorem
open GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace
open OperatorGeometricMean
open Module.End Polynomial
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ] [Nontrivial ℋ]
attribute [local instance] LiebAndoTrace.geometryNonnegSpectrumClass
omit [FiniteDimensional ℂ ℋ]
namespace LiebAndoTrace
theorem _root_.solution
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {A : (ℋ →L[ℂ] ℋ)} (hA : A ∈ pdSet (ℋ := ℋ)) :
    A ^ p ∈ pdSet (ℋ := ℋ) := by
  rcases hp with ⟨_, _⟩
  rcases hA with ⟨hA_sa, hA_spec⟩
  obtain ⟨r, hr, hrA⟩ :=
    (CFC.exists_pos_algebraMap_le_iff (A := (ℋ →L[ℂ] ℋ)) (a := A) hA_sa).2 hA_spec
  have hstrict : IsStrictlyPositive A := by
    apply CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mpr
    exact ⟨hA_sa,
      (CFC.exists_pos_algebraMap_le_iff (A := (ℋ →L[ℂ] ℋ)) (a := A) hA_sa).1
        ⟨r, hr, hrA⟩⟩
  change IsSelfAdjoint (A ^ p) ∧ spectrum ℝ (A ^ p) ⊆ Set.Ioi 0
  simpa [Set.subset_def] using
    CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp (IsStrictlyPositive.rpow A p hstrict)
end LiebAndoTrace
