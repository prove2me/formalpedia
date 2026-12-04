-- Prove2me | Definitions.hex_b0.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightPolynomialReflectionSumStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightPolynomialReflectionSumStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:38:40.950783+00:00
-- url     : https://prove2.me/theorems/b0a9b892-a8c7-5c55-9cbf-3b03b83aa585
-- title:
--   Height Polynomial Reflection Sum Statement
-- statement:
--   Definitions and structural lemmas for Height Polynomial Reflection Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightPolynomialReflectionSumStatement.lean

import Mathlib
import Definitions.hex_60.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightPolynomialReflectionSum
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree


