-- Prove2me | Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:31.062318+00:00
-- url     : https://prove2.me/theorems/97809a84-59d6-55cb-a3b1-816c746b50fc
-- title:
--   Perm Matrix Mul Apply
-- statement:
--   Definitions and structural lemmas for Perm Matrix Mul Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PermMatrixMulApply.lean

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
section Perm
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
theorem permMatrix_apply' (σ : Equiv.Perm n) (i j : n) :
    (σ.permMatrix R) i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
theorem permMatrix_mul_apply (σ τ : Equiv.Perm n) (i j : n) :
    (σ.permMatrix R * τ.permMatrix R) i j = if τ (σ i) = j then 1 else 0 := by
  simp only [Matrix.mul_apply, permMatrix_apply', ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp
def permU (σ : Equiv.Perm n) : GL n R :=
  ⟨σ.permMatrix R, σ⁻¹.permMatrix R, by
    ext i j
    rw [permMatrix_mul_apply, Matrix.one_apply]
    simp, by
    ext i j
    rw [permMatrix_mul_apply, Matrix.one_apply]
    simp⟩
end Perm
section Basic
variable {L : Type} [Field L] [NumberField L]
end Basic
section Index
variable {L : Type} [Field L] [NumberField L]
end Index
section Stab
variable {L : Type} [Field L] [NumberField L]
end Stab
section Low
variable {R : Type} [CommRing R]
end Low
end PositivityTheory.KB.AffineStabilizerVanishing
end


