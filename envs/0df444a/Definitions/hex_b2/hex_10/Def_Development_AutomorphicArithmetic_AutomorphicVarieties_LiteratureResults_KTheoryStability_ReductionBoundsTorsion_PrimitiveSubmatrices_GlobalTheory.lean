-- Prove2me | Definitions.hex_b2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_GlobalTheory
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_GlobalTheory
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:33:17.470871+00:00
-- url     : https://prove2.me/theorems/b210d46b-5173-522d-9d2e-95c685c6dc06
-- title:
--   Global Theory
-- statement:
--   Definitions and structural lemmas for Global Theory, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrimitiveSubmatrices/GlobalTheory.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PositivityTheory.KB.PsiBlockMatrix
variable (R : Type) [CommRing R]
def ee (q n : ℕ) : Fin n × Fin q ≃ Fin (q * n) := (Equiv.prodComm _ _).trans finProdFinEquiv
def blkM (q n : ℕ) : (Fin q → Matrix (Fin n) (Fin n) R) →* Matrix (Fin (q * n)) (Fin (q * n)) R where
  toFun a := Matrix.reindex (ee q n) (ee q n) (Matrix.blockDiagonal a)
  map_one' := by simp
  map_mul' a b := by
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
    rfl
def blk (q n : ℕ) : (Fin q → GL (Fin n) R) →* GL (Fin (q * n)) R :=
  (Units.map (blkM R q n)).comp MulEquiv.piUnits.symm.toMonoidHom
end PositivityTheory.KB.PsiBlockMatrix


