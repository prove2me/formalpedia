-- Prove2me | Definitions.hex_60.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightPolynomialReflectionSum
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightPolynomialReflectionSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T07:15:23.23748+00:00
-- url     : https://prove2.me/theorems/603c7713-7dfd-5675-ad8a-6efdca1c2f7f
-- title:
--   Height Polynomial Reflection Sum
-- statement:
--   Definitions and structural lemmas for Height Polynomial Reflection Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightPolynomialReflectionSum.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_32.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SquareSystemPolarVanishingStatement
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSquareRegularizedConvergenceStatement
import Definitions.hex_cf.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SquarePolarIntegralIdentityStatement
import Definitions.hex_92.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolarIdentityFromSymmetricFormsStatement
import Definitions.hex_8e.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositiveStatement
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


