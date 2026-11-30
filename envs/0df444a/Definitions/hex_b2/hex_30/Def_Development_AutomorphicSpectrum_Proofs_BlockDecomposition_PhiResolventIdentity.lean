-- Prove2me | Definitions.hex_b2.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiResolventIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiResolventIdentity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:42:25.717386+00:00
-- url     : https://prove2.me/theorems/b230662d-79bd-5338-9b25-878b105894c9
-- title:
--   Phi Resolvent Identity
-- statement:
--   Definitions and structural lemmas for Phi Resolvent Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiResolventIdentity.lean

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


