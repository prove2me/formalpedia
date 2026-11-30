-- Prove2me | Definitions.hex_ff.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPartialEqRightWordStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPartialEqRightWordStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:29:10.36586+00:00
-- url     : https://prove2.me/theorems/ffdafdbe-48e1-51b6-87d6-58ebc806e921
-- title:
--   Chart Partial Eq Right Word Statement
-- statement:
--   Definitions and structural lemmas for Chart Partial Eq Right Word Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWordStatement.lean

import Mathlib
import Definitions.hex_15.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPartialEqRightWord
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


