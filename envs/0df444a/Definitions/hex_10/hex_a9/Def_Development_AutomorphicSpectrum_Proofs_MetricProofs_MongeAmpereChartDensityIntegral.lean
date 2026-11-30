-- Prove2me | Definitions.hex_10.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereChartDensityIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereChartDensityIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:11:31.429141+00:00
-- url     : https://prove2.me/theorems/10a973cb-8a21-4bf1-adb7-9234548e9951
-- title:
--   Monge Ampere Chart Density Integral
-- statement:
--   Definitions and structural lemmas for Monge Ampere Chart Density Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereChartDensityIntegral.lean

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB
end GlobalTheory.CompanionTheory.Ar.PB


