-- Prove2me | Definitions.hex_b0.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartCompactSupportContinuousStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartCompactSupportContinuousStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:55.145683+00:00
-- url     : https://prove2.me/theorems/b06c316d-3f44-56f3-9ca0-a4dc50cf8c0b
-- title:
--   Chart Compact Support Continuous Statement
-- statement:
--   Definitions and structural lemmas for Chart Compact Support Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartCompactSupportContinuousStatement.lean

import Mathlib
import Definitions.hex_13.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartCompactSupportContinuous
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


