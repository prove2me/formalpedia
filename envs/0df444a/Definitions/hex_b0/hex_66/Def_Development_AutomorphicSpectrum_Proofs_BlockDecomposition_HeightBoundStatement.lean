-- Prove2me | Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:43:17.019424+00:00
-- url     : https://prove2.me/theorems/b0661e92-9ca2-554b-b921-8dc29939081d
-- title:
--   Height Bound Statement
-- statement:
--   Definitions and structural lemmas for Height Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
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
open scoped NNReal
namespace GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
section Lift
variable {O : Type} [CommRing O] [IsLocalRing O]
end Lift
section Field
variable {L : Type} [Field L]
end Field
section Main
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
def diagU (δ : Fin n → Lˣ) : GL (Fin n) L where
  val := diagonal fun j => (δ j : L)
  inv := diagonal fun j => ((δ j)⁻¹ : Lˣ).1
  val_inv := by simp [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  inv_val := by simp [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
end Main
end GlobalTheory.CompanionTheory.Jp.Hgt
end


