-- Prove2me | Definitions.hex_60.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirRightLaplacianFormulaStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirRightLaplacianFormulaStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:18.857696+00:00
-- url     : https://prove2.me/theorems/60c64580-bda4-5d20-ad88-71fcb5c63141
-- title:
--   Casimir Right Laplacian Formula Statement
-- statement:
--   Definitions and structural lemmas for Casimir Right Laplacian Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirRightLaplacianFormulaStatement.lean

import Mathlib
import Definitions.hex_40.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirRightLaplacianFormula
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


