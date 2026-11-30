-- Prove2me | Definitions.hex_1f.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyIdentityOfLengthFunctionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyIdentityOfLengthFunctionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:48:11.803633+00:00
-- url     : https://prove2.me/theorems/1f5b7f68-3bd6-570c-af23-cde5fdae098c
-- title:
--   Energy Identity Of Length Function Statement
-- statement:
--   Definitions and structural lemmas for Energy Identity Of Length Function Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyIdentityOfLengthFunctionStatement.lean

import Mathlib
import Definitions.hex_6f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyIdentityOfLengthFunction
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


