-- Prove2me | Definitions.hex_a7.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixExpCurveDerivativeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixExpCurveDerivativeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:50:09.419416+00:00
-- url     : https://prove2.me/theorems/a7ba1811-dafb-57ca-914a-6fa45573a9e7
-- title:
--   Matrix Exp Curve Derivative Statement
-- statement:
--   Definitions and structural lemmas for Matrix Exp Curve Derivative Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixExpCurveDerivativeStatement.lean

import Mathlib
import Definitions.hex_5f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixExpCurveDerivative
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


