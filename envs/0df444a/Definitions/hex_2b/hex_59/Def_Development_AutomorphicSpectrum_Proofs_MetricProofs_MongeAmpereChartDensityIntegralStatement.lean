-- Prove2me | Definitions.hex_2b.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereChartDensityIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereChartDensityIntegralStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:39:30.140339+00:00
-- url     : https://prove2.me/theorems/2b590247-9464-43b3-bd52-18aac18327dd
-- title:
--   Monge Ampere Chart Density Integral Statement
-- statement:
--   Definitions and structural lemmas for Monge Ampere Chart Density Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereChartDensityIntegralStatement.lean

import Mathlib
import Definitions.hex_10.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereChartDensityIntegral
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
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


