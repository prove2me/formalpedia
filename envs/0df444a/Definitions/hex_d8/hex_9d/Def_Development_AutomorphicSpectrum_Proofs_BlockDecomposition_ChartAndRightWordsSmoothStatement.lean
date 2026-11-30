-- Prove2me | Definitions.hex_d8.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmoothStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmoothStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:29:04.95573+00:00
-- url     : https://prove2.me/theorems/d89df043-0228-52bb-a73d-0234b963bc45
-- title:
--   Chart And Right Words Smooth Statement
-- statement:
--   Definitions and structural lemmas for Chart And Right Words Smooth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartAndRightWordsSmoothStatement.lean

import Mathlib
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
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


