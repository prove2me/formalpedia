-- Prove2me | Definitions.hex_bb.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarChartIntegralComparisonStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarChartIntegralComparisonStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:24:03.054783+00:00
-- url     : https://prove2.me/theorems/bbd74ab1-4a85-59cc-a462-acc87e1d2f9f
-- title:
--   Haar Chart Integral Comparison Statement
-- statement:
--   Definitions and structural lemmas for Haar Chart Integral Comparison Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarChartIntegralComparisonStatement.lean

import Mathlib
import Definitions.hex_c4.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarChartIntegralComparison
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


