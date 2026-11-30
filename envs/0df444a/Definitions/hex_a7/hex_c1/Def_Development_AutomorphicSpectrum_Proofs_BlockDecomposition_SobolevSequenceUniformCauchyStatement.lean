-- Prove2me | Definitions.hex_a7.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSequenceUniformCauchyStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSequenceUniformCauchyStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:54:39.499803+00:00
-- url     : https://prove2.me/theorems/a7c1d1c9-be14-5aba-b046-0266306abd0b
-- title:
--   Sobolev Sequence Uniform Cauchy Statement
-- statement:
--   Definitions and structural lemmas for Sobolev Sequence Uniform Cauchy Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSequenceUniformCauchyStatement.lean

import Mathlib
import Definitions.hex_1e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSequenceUniformCauchy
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


