-- Prove2me | Definitions.hex_29.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowMatrix
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowMatrix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:23:03.900181+00:00
-- url     : https://prove2.me/theorems/297bc86c-a55d-5863-ae26-0473852fb0ee
-- title:
--   Kernel Row Matrix
-- statement:
--   Definitions and structural lemmas for Kernel Row Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowMatrix.lean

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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
namespace GlobalTheory.CompanionTheory.KerFc.RowLin
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.KerFc.RowLin
namespace GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.KerFc


