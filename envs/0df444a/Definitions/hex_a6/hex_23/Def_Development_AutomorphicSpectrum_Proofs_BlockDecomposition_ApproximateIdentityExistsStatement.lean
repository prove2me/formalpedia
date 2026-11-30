-- Prove2me | Definitions.hex_a6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApproximateIdentityExistsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApproximateIdentityExistsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:44:50.131959+00:00
-- url     : https://prove2.me/theorems/a623a10b-287e-54de-ac08-e0f5009a8a8f
-- title:
--   Approximate Identity Exists Statement
-- statement:
--   Definitions and structural lemmas for Approximate Identity Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ApproximateIdentityExistsStatement.lean

import Mathlib
import Definitions.hex_7f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApproximateIdentityExists
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section


