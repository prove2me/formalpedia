-- Prove2me | Definitions.hex_5b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDerivativeSystemSmoothStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDerivativeSystemSmoothStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:55.954579+00:00
-- url     : https://prove2.me/theorems/5bc2a3bd-1055-55e1-aace-ab26a2337acb
-- title:
--   Closed Derivative System Smooth Statement
-- statement:
--   Definitions and structural lemmas for Closed Derivative System Smooth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedDerivativeSystemSmoothStatement.lean

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDerivativeSystemSmooth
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


