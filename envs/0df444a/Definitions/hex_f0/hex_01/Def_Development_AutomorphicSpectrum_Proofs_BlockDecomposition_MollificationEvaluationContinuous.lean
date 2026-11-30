-- Prove2me | Definitions.hex_f0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationEvaluationContinuous
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationEvaluationContinuous
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:49:15.904053+00:00
-- url     : https://prove2.me/theorems/f0016768-4f21-4546-8c15-795fc83120fd
-- title:
--   Mollification Evaluation Continuous
-- statement:
--   Definitions and structural lemmas for Mollification Evaluation Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationEvaluationContinuous.lean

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.PresSobA.MolBounded
open GlobalTheory.CompanionTheory.SobGL.HaarDom
variable {n : ℕ}
end GlobalTheory.CompanionTheory.PresSobA.MolBounded


