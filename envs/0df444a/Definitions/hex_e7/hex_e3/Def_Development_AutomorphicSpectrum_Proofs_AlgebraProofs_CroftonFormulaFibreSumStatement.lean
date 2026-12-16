-- Prove2me | Definitions.hex_e7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaFibreSumStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaFibreSumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:11:38.885305+00:00
-- url     : https://prove2.me/theorems/e7e33b50-9aa6-5a57-a2e8-9ffdce287d81
-- title:
--   Crofton Formula Fibre Sum Statement
-- statement:
--   Definitions and structural lemmas for Crofton Formula Fibre Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CroftonFormulaFibreSumStatement.lean

import Mathlib
import Definitions.hex_ee.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaFibreSum
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_a5.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaOpenConeStatement
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectationStatement
import Definitions.hex_98.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOverStatement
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


