-- Prove2me | Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:11:04.013848+00:00
-- url     : https://prove2.me/theorems/023bc736-9a0b-49f1-a3e1-d99c7fc08a57
-- title:
--   Has Prod Moebius Conv Of Norm Le
-- statement:
--   Definitions and structural lemmas for Has Prod Moebius Conv Of Norm Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LSeries.notation ArithmeticFunction.Moebius
open LSeries
namespace GlobalTheory.CompanionTheory.SquareEuler
variable {M : ℕ} (c : DirichletCharacter ℂ M) {N : ℕ → ℂ} {s : ℂ}
end GlobalTheory.CompanionTheory.SquareEuler


