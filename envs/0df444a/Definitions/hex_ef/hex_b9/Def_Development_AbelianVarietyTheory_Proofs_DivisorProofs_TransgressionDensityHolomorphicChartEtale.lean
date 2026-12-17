-- Prove2me | Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionDensityHolomorphicChartEtale
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionDensityHolomorphicChartEtale
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:09:00.642614+00:00
-- url     : https://prove2.me/theorems/efb97fff-fc23-5d68-8883-50ec60d8d206
-- title:
--   Transgression Density Holomorphic Chart Etale
-- statement:
--   Definitions and structural lemmas for Transgression Density Holomorphic Chart Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransgressionDensityHolomorphicChartEtale.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernDensityFrameIndepChartJacobianFactor
import Definitions.hex_19.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopCoeffComplexGermCongrStatement
import Definitions.hex_23.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopCoeffHolomorphicFrameChangeStatement
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopCoeffCompHolomorphicJacobianSqStatement
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChangeOfFrameHolomorphicInvertibleHolomorphicChaStatement
import Definitions.hex_50.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnHolomorphicChartTransEtaleChartStatement
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtHolomorphicComplexChartOfSmoothAtStatement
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


