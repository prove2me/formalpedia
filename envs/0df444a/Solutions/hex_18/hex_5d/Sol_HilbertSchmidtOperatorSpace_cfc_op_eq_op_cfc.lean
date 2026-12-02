-- Prove2me | solution 1 for HilbertSchmidtOperatorSpace.cfc_op_eq_op_cfc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:34.305158+00:00
-- url     : https://prove2.me/submissions/bcecb216-8e6d-47ff-8224-c031f9c1e84f

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_93.hex_53.Def_Quantum_TraceInequality_HilbertSchmidtOperatorSpace
import Theorems.hex_0f.hex_8d.Thm_HilbertSchmidtOperatorSpace_isSelfAdjoint_op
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
open HilbertSchmidtOperatorSpace
open LownerHeinzTheorem
universe u
noncomputable section
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ]
namespace HilbertSchmidtOperatorSpace
theorem _root_.solution [ContinuousFunctionalCalculus ℝ (QuantumState.B ℋ) IsSelfAdjoint]
    [ContinuousFunctionalCalculus ℝ ((QuantumState.B ℋ)ᵐᵒᵖ) IsSelfAdjoint] [Nontrivial
        (QuantumState.B ℋ)]
    (f : ℝ → ℝ) (A : QuantumState.B ℋ) (hA : IsSelfAdjoint A)
    (hf : ContinuousOn f (spectrum ℝ A)) :
    cfc (R := ℝ) (A := (QuantumState.B ℋ)ᵐᵒᵖ) (p := IsSelfAdjoint) f (MulOpposite.op A) =
      MulOpposite.op (cfcR f A) := by
  let φ : (ℋ →L[ℂ] ℋ) →⋆ₐ[ℝ] (ℋ →L[ℂ] ℋ)ᵐᵒᵖ := opStarHSStarAlgHom (ℋ := ℋ)
  have hφ : Continuous φ := by
    exact LinearMap.continuous_of_finiteDimensional (opStarHSLinearMap (ℋ := ℋ))
  have hopA : IsSelfAdjoint (MulOpposite.op A : (ℋ →L[ℂ] ℋ)ᵐᵒᵖ) := isSelfAdjoint_op
      (A := A) hA
  have hφA : IsSelfAdjoint (φ A) := hA.map φ
  have hcfcA :
      IsSelfAdjoint (cfc (R := ℝ) (A := (ℋ →L[ℂ] ℋ)) (p := IsSelfAdjoint) f A) := by
    simp [IsSelfAdjoint.cfc (f := f) (a := A)]
  have hopcfcA :
      IsSelfAdjoint
        (MulOpposite.op (cfc (R := ℝ) (A := (ℋ →L[ℂ] ℋ)) (p := IsSelfAdjoint) f A)
            : (ℋ →L[ℂ] ℋ)ᵐᵒᵖ) :=
    isSelfAdjoint_op (A := cfc (R := ℝ) (A := (ℋ →L[ℂ] ℋ)) (p := IsSelfAdjoint) f A) hcfcA
  have hmap := StarAlgHom.map_cfc (φ := φ) (f := f) (a := A)
    (hf := hf) (hφ := hφ) (ha := hA) (hφa := hφA)
  simpa [φ, opStarHSStarAlgHom, cfcR, hA.star_eq, hopA.star_eq, hcfcA.star_eq,
    hopcfcA.star_eq] using hmap.symm
end HilbertSchmidtOperatorSpace
