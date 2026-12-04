-- Prove2me | Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartGramFirstEntryStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartGramFirstEntryStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:20:20.270363+00:00
-- url     : https://prove2.me/theorems/2ebc9821-182a-5891-95f1-35a6b79e58f5
-- title:
--   Chart Gram First Entry Statement
-- statement:
--   Definitions and structural lemmas for Chart Gram First Entry Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartGramFirstEntryStatement.lean

import Mathlib
import Definitions.hex_c4.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartGramFirstEntry
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage


