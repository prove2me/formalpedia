-- Prove2me | Definitions.hex_62.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerPotentialLocallyIntegrableBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerPotentialLocallyIntegrableBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:18:39.382308+00:00
-- url     : https://prove2.me/theorems/621f7fad-7af6-509b-a50b-06eeec3767a8
-- title:
--   Kaehler Potential Locally Integrable Bound
-- statement:
--   Definitions and structural lemmas for Kaehler Potential Locally Integrable Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerPotentialLocallyIntegrableBound.lean

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_46.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixSmoothInvertible
import Definitions.hex_06.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialChartSmoothFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Topology Set MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ChernReg
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ChernReg.RhoSmooth
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.FinChart
end GlobalTheory.ChernReg.RhoSmooth


