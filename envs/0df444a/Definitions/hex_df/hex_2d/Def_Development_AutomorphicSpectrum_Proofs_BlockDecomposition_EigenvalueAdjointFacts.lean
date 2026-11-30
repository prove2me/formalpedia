-- Prove2me | Definitions.hex_df.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvalueAdjointFacts
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvalueAdjointFacts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:27:05.766047+00:00
-- url     : https://prove2.me/theorems/df2d4450-a466-5cdf-9494-150866f6a186
-- title:
--   Eigenvalue Adjoint Facts
-- statement:
--   Definitions and structural lemmas for Eigenvalue Adjoint Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EigenvalueAdjointFacts.lean

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
namespace GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.KerFc


