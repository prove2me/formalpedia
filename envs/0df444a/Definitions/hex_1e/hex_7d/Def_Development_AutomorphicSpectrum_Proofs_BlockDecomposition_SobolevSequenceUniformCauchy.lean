-- Prove2me | Definitions.hex_1e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSequenceUniformCauchy
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSequenceUniformCauchy
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:44:24.290296+00:00
-- url     : https://prove2.me/theorems/1e7d774a-53bc-5e26-8cc6-e349bd9cc0e5
-- title:
--   Sobolev Sequence Uniform Cauchy
-- statement:
--   Definitions and structural lemmas for Sobolev Sequence Uniform Cauchy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSequenceUniformCauchy.lean

import Mathlib
import Definitions.hex_4b.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevPointwiseBound
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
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
namespace GlobalTheory.CompanionTheory.PresSobA.RwCauchy
end GlobalTheory.CompanionTheory.PresSobA.RwCauchy


