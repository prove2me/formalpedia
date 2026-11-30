-- Prove2me | Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:37:02.030867+00:00
-- url     : https://prove2.me/theorems/c80da4db-3eac-411c-964d-cc316fcc5931
-- title:
--   Piece Unit Set Eq Smoothing Mul Piece Raw
-- statement:
--   Definitions and structural lemmas for Piece Unit Set Eq Smoothing Mul Piece Raw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceUnitSetEqSmoothingMulPieceRaw.lean

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace GlobalTheory.KummerEisensteinGalois.Smoothing
variable {K : Type*} [Field K] [CharZero K]
def diagGL {R : Type*} [CommRing R] (u v : Rˣ) : GL (Fin 2) R :=
  ⟨Matrix.diagonal ![(u : R), v], Matrix.diagonal ![((u⁻¹ : Rˣ) : R), ((v⁻¹ : Rˣ) : R)],
   by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> simp,
   by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> simp⟩
end GlobalTheory.KummerEisensteinGalois.Smoothing


