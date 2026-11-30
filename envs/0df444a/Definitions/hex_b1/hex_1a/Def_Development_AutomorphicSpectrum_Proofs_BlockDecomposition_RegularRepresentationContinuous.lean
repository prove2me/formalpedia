-- Prove2me | Definitions.hex_b1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuous
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuous
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:52:31.502969+00:00
-- url     : https://prove2.me/theorems/b11a95a4-6e26-5d3f-9cb8-58c522dbd82f
-- title:
--   Regular Representation Continuous
-- statement:
--   Definitions and structural lemmas for Regular Representation Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularRepresentationContinuous.lean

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
namespace GlobalTheory.CompanionTheory.PresSobA
end GlobalTheory.CompanionTheory.PresSobA


