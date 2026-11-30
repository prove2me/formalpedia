-- Prove2me | Definitions.hex_47.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuousStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuousStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:12:31.579577+00:00
-- url     : https://prove2.me/theorems/47a286a2-ffa3-5ff3-8a1a-8a30c16b2d3f
-- title:
--   Regular Representation Continuous Statement
-- statement:
--   Definitions and structural lemmas for Regular Representation Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularRepresentationContinuousStatement.lean

import Mathlib
import Definitions.hex_b1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuous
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


