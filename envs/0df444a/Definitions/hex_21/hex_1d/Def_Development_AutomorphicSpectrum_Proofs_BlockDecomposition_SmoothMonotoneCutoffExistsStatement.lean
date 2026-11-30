-- Prove2me | Definitions.hex_21.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMonotoneCutoffExistsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMonotoneCutoffExistsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:34:55.935354+00:00
-- url     : https://prove2.me/theorems/211d6951-d68c-5f14-b5e4-dec3fe830f90
-- title:
--   Smooth Monotone Cutoff Exists Statement
-- statement:
--   Definitions and structural lemmas for Smooth Monotone Cutoff Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothMonotoneCutoffExistsStatement.lean

import Mathlib
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMonotoneCutoffExists
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


