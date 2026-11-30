-- Prove2me | Definitions.hex_f4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCubeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCubeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:02.670398+00:00
-- url     : https://prove2.me/theorems/f49eca72-e3f8-5828-aef4-1561ac31bb87
-- title:
--   Poincare Value Bound On Cube Statement
-- statement:
--   Definitions and structural lemmas for Poincare Value Bound On Cube Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCubeStatement.lean

import Mathlib
import Definitions.hex_e2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCube
import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


