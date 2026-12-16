-- Prove2me | Definitions.hex_eb.hex_12.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CroftonFormulaFibreSum
-- name    : Development_WeilBound_CoreStatements_CommonZeroEvaluation_CroftonFormulaFibreSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:41:15.076965+00:00
-- url     : https://prove2.me/theorems/eb1248ba-3851-5afe-8725-78dc20ade921
-- title:
--   Crofton Formula Fibre Sum
-- statement:
--   Definitions and structural lemmas for Crofton Formula Fibre Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/CroftonFormulaFibreSum.lean

import Mathlib
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralMass
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_a5.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaOpenConeStatement
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectationStatement
import Definitions.hex_98.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOverStatement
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
namespace ModelDimension.FnCrofton
end ModelDimension.FnCrofton


