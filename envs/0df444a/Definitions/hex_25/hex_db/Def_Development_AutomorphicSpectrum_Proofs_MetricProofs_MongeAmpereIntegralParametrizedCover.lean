-- Prove2me | Definitions.hex_25.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralParametrizedCover
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralParametrizedCover
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:47:23.735503+00:00
-- url     : https://prove2.me/theorems/25db82f0-6026-50ad-a944-c2b40752824a
-- title:
--   Monge Ampere Integral Parametrized Cover
-- statement:
--   Definitions and structural lemmas for Monge Ampere Integral Parametrized Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereIntegralParametrizedCover.lean

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_2b.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereChartDensityIntegralStatement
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
section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
end
end GlobalTheory.CompanionTheory.Ar.PB


