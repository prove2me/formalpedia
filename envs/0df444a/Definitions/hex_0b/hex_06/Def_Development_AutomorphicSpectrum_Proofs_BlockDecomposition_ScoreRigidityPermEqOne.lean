-- Prove2me | Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T17:39:58.826413+00:00
-- url     : https://prove2.me/theorems/0b0655ea-3862-5264-bf1a-b76a8dc40162
-- title:
--   Score Rigidity Perm Eq One
-- statement:
--   Definitions and structural lemmas for Score Rigidity Perm Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
namespace GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}
def rk (lev : Fin n → ℕ) : Fin n → ℤ := fun a => -((n : ℤ) + 1) * (lev a : ℤ) + ((a : ℕ) : ℤ)
end GlobalTheory.CompanionTheory.CoefId.Unique


