-- Prove2me | Definitions.hex_cc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PsumGaloisUnitPiece
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PsumGaloisUnitPiece
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:01:23.661796+00:00
-- url     : https://prove2.me/theorems/cc9d0563-cf23-48e6-8911-b9201ddba64b
-- title:
--   Psum Galois Unit Piece
-- statement:
--   Definitions and structural lemmas for Psum Galois Unit Piece, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PsumGaloisUnitPiece.lean

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_63.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZpowCongrOfModEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open Finset
open scoped Classical
namespace GlobalTheory.KummerEisensteinGalois
def diagOneUnit {R : Type} [CommRing R] (b : Rˣ) : GL (Fin 2) R :=
  ⟨Matrix.diagonal ![1, (b : R)], Matrix.diagonal ![1, ((b⁻¹ : Rˣ) : R)],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; fin_cases i <;> simp,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; fin_cases i <;> simp⟩
end GlobalTheory.KummerEisensteinGalois


