-- Prove2me | Definitions.hex_80.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRrEqZeroStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRrEqZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:30:59.867359+00:00
-- url     : https://prove2.me/theorems/8083aecc-1830-53db-b5e2-0826776f39b1
-- title:
--   Integral Rr Eq Zero Statement
-- statement:
--   Definitions and structural lemmas for Integral Rr Eq Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRrEqZeroStatement.lean

import Mathlib
import Definitions.hex_f1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRrEqZero
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


