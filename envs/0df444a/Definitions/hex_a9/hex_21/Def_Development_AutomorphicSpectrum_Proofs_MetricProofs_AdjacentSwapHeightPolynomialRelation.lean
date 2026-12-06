-- Prove2me | Definitions.hex_a9.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdjacentSwapHeightPolynomialRelation
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_AdjacentSwapHeightPolynomialRelation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:01:31.140067+00:00
-- url     : https://prove2.me/theorems/a92171ca-bbdb-5787-92e3-d2d6adb5a5b0
-- title:
--   Adjacent Swap Height Polynomial Relation
-- statement:
--   Definitions and structural lemmas for Adjacent Swap Height Polynomial Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdjacentSwapHeightPolynomialRelation.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_b0.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightPolynomialReflectionSumStatement
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_d4.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EtaleAwayOfIsEtaleAtOffSubmonoid
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GlobalTheory.CompanionTheory.Ar.PB
end GlobalTheory.CompanionTheory.Ar.PB


