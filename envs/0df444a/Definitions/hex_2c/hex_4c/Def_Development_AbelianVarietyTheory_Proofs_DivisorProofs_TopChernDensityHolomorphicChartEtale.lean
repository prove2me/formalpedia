-- Prove2me | Definitions.hex_2c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopChernDensityHolomorphicChartEtale
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopChernDensityHolomorphicChartEtale
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:54:51.219816+00:00
-- url     : https://prove2.me/theorems/2c4c8688-ea72-5763-a77b-22834da22a04
-- title:
--   Top Chern Density Holomorphic Chart Etale
-- statement:
--   Definitions and structural lemmas for Top Chern Density Holomorphic Chart Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopChernDensityHolomorphicChartEtale.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_07.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnHolomorphicChartTransEtaleChart
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopDensityEqPolarisedTopChernStatement
import Definitions.hex_86.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffCurvatureCompHolomorphicStatement
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernDensityFrameIndepChartJacobianFactor
import Definitions.hex_ee.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLocalInverseOfInjOn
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


