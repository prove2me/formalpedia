-- Prove2me | Definitions.hex_3a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumTermDiscreteValuation
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumTermDiscreteValuation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:40:34.562417+00:00
-- url     : https://prove2.me/theorems/3a755f24-d792-59f4-b786-b596dbcfa038
-- title:
--   Power Sum Term Discrete Valuation
-- statement:
--   Definitions and structural lemmas for Power Sum Term Discrete Valuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/PowerSumTermDiscreteValuation.lean

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_0b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairPowerSumValueStatement
import Definitions.hex_fc.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberMulExpandStatement
import Definitions.hex_da.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairValueLinearStatement
import Definitions.hex_ce.hex_de.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalPairPowerSumVanishStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)


