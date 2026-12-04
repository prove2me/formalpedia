-- Prove2me | Definitions.hex_37.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceGramUnitScalingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceGramUnitScalingStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:57:30.174215+00:00
-- url     : https://prove2.me/theorems/37d90a9b-eee7-5ae9-8a84-1e8f6f437ed0
-- title:
--   Trace Gram Unit Scaling Statement
-- statement:
--   Definitions and structural lemmas for Trace Gram Unit Scaling Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceGramUnitScalingStatement.lean

import Mathlib
import Definitions.hex_1c.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceGramUnitScaling
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free


