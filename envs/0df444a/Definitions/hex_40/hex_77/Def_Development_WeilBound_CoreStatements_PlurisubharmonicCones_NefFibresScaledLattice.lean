-- Prove2me | Definitions.hex_40.hex_77.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NefFibresScaledLattice
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_NefFibresScaledLattice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:43:25.655237+00:00
-- url     : https://prove2.me/theorems/40774373-ef4b-488e-af3e-0f21ae548f0d
-- title:
--   Nef Fibres Scaled Lattice
-- statement:
--   Definitions and structural lemmas for Nef Fibres Scaled Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/NefFibresScaledLattice.lean

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_0e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitSectionDivisorEq
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
namespace LevelTowerAlt
namespace N1
section
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
end
end N1
open N1
end LevelTowerAlt


