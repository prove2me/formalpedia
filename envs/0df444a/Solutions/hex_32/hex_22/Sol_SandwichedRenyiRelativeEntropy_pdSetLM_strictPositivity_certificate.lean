-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.pdSetLM_strictPositivity_certificate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:42:24.427606+00:00
-- url     : https://prove2.me/submissions/65137f4a-da09-499e-8557-ce7bb7abfb5c

import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Theorems.hex_3f.hex_30.Thm_GeneralizedPerspectiveFunction_pdSet_membership_certificate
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


section
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]
private lemma strictlyPositive_toContinuousLinearMap_iff (A : L ℋ) :
    IsStrictlyPositive A.toContinuousLinearMap ↔ IsStrictlyPositive A := by
  rw [IsStrictlyPositive.iff_of_unital, IsStrictlyPositive.iff_of_unital]
  exact and_congr
    (by
      change (0 : B ℋ) ≤ A.toContinuousLinearMap ↔ (0 : L ℋ) ≤ A
      simpa using
        (ContinuousLinearMap.coe_le_coe_iff
          (0 : B ℋ) A.toContinuousLinearMap).symm)
    (by
      simpa using
        (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap
          (𝕜 := ℂ) (E := ℋ) (f := A.toContinuousLinearMap)))
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution (A : L ℋ) :
    A ∈ pdSetLM (ℋ := ℋ) ↔ IsStrictlyPositive A := by
  change A.toContinuousLinearMap ∈ pdSet (ℋ := ℋ) ↔ IsStrictlyPositive A
  exact (pdSet_membership_certificate A.toContinuousLinearMap).trans
    (strictlyPositive_toContinuousLinearMap_iff A)
end SandwichedRenyiRelativeEntropy
