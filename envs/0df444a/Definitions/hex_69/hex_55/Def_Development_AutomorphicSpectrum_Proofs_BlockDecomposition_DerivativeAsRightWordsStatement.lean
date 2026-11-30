-- Prove2me | Definitions.hex_69.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWordsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWordsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:29:51.375528+00:00
-- url     : https://prove2.me/theorems/69556965-bf3c-4d9b-a592-44231257c18e
-- title:
--   Derivative As Right Words Statement
-- statement:
--   Definitions and structural lemmas for Derivative As Right Words Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeAsRightWordsStatement.lean

import Mathlib
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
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
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


