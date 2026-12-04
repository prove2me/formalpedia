-- Prove2me | Definitions.hex_6e.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIntegralFormulaHyperbolicStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIntegralFormulaHyperbolicStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:51:58.922129+00:00
-- url     : https://prove2.me/theorems/6e573db5-7496-538f-b341-40e03322c5f2
-- title:
--   Chart Integral Formula Hyperbolic Statement
-- statement:
--   Definitions and structural lemmas for Chart Integral Formula Hyperbolic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIntegralFormulaHyperbolicStatement.lean

import Mathlib
import Definitions.hex_6c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIntegralFormulaHyperbolic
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


