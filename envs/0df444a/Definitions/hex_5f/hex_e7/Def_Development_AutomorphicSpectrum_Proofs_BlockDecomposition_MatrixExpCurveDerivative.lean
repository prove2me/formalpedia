-- Prove2me | Definitions.hex_5f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixExpCurveDerivative
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixExpCurveDerivative
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:41:47.681399+00:00
-- url     : https://prove2.me/theorems/5fe70b3f-bfc8-5393-9a27-e79de368c005
-- title:
--   Matrix Exp Curve Derivative
-- statement:
--   Definitions and structural lemmas for Matrix Exp Curve Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixExpCurveDerivative.lean

import Mathlib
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
noncomputable section
namespace GlobalTheory.CompanionTheory.PresSobA.ExpCurve
section Entries
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end Entries
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.PresSobA.ExpCurve


