-- Prove2me | Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:57:42.539956+00:00
-- url     : https://prove2.me/theorems/bcbed971-195d-552e-950e-cfdb5e9b268c
-- title:
--   Derivative As Right Words
-- statement:
--   Definitions and structural lemmas for Derivative As Right Words, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeAsRightWords.lean

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.SobGL.Expand
variable {n : ℕ}
def co (q : Idx n) (M : Mat n) : ℝ := if q.1 then (M q.2.1 q.2.2).re else (M q.2.1 q.2.2).im
end GlobalTheory.CompanionTheory.SobGL.Expand


