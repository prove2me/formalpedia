-- Prove2me | Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:43:16.930314+00:00
-- url     : https://prove2.me/theorems/bd593759-ed41-5642-a004-f881648ab0b2
-- title:
--   Positivity Statement
-- statement:
--   Definitions and structural lemmas for Positivity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean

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
set_option linter.unusedSectionVars false
open Matrix
namespace GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
def hC (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (a : ℕ) (g : GL (Ix n) k) : ℂ :=
  ∑ Y : Matrix (Fin n) (Fin n) k,
    (starRingEnd ℂ) (ψ₀ (Matrix.trace (Y * β))) * (Fintype.card k : ℂ) ^ (a * iD (g * nU Y))
def wM : GL (Ix n) k where
  val := fromBlocks 0 1 1 0
  inv := fromBlocks 0 1 1 0
  val_inv := by simp [fromBlocks_multiply, ← fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, ← fromBlocks_one]
abbrev sV (V W : Submodule k (Fin n → k)) (Y : Matrix (Fin n) (Fin n) k) : Type :=
  {c : Fin n → k // c ∈ V ∧ c ᵥ* Y ∈ W}
end GlobalTheory.CompanionTheory.Jp.Pos
end


