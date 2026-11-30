-- Prove2me | Definitions.hex_b2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLpTwoOfCpt
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLpTwoOfCpt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:04:02.843077+00:00
-- url     : https://prove2.me/theorems/b2ece062-59ac-5eec-a4a8-15399b0a55de
-- title:
--   Mem Lp Two Of Cpt
-- statement:
--   Definitions and structural lemmas for Mem Lp Two Of Cpt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemLpTwoOfCpt.lean

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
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
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
namespace GlobalTheory.CompanionTheory.WaveCp.SqInt
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.WaveCp.SqInt


