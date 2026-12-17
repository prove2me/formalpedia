-- Prove2me | Definitions.hex_6e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionCorrectionIsTopDegreeForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionCorrectionIsTopDegreeForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:16:09.254687+00:00
-- url     : https://prove2.me/theorems/6e15c02c-6a7d-5f70-b01b-fba49f943918
-- title:
--   Transgression Correction Is Top Degree Form
-- statement:
--   Definitions and structural lemmas for Transgression Correction Is Top Degree Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransgressionCorrectionIsTopDegreeForm.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernDensityFrameIndepChartJacobianFactor
import Definitions.hex_1c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtTransgressionTopCoeffComplexStatement
import Definitions.hex_ae.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionDensityHolomorphicChartEtaleStatement
import Definitions.hex_2e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AemeasurableChartOfLocallyContinuousDensityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
namespace GlobalTheory.GoodTop
end GlobalTheory.GoodTop


