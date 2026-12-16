-- Prove2me | Definitions.hex_a5.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaOpenConeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaOpenConeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:05:47.597602+00:00
-- url     : https://prove2.me/theorems/a586133d-8e8b-5ec7-87ef-a881de1f6b82
-- title:
--   Crofton Formula Open Cone Statement
-- statement:
--   Definitions and structural lemmas for Crofton Formula Open Cone Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CroftonFormulaOpenConeStatement.lean

import Mathlib
import Definitions.hex_fd.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaOpenCone
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_5d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HausdorffConeBallMeasureStatement
import Definitions.hex_bc.hex_14.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BallAverageFibreCountStatement
import Definitions.hex_ee.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegreeStatement
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal


