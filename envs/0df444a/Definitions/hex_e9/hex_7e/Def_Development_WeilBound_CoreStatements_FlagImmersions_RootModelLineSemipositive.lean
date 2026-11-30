-- Prove2me | Definitions.hex_e9.hex_7e.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootModelLineSemipositive
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_RootModelLineSemipositive
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:30:50.967268+00:00
-- url     : https://prove2.me/theorems/e97e52fa-381c-53bb-8042-7f51c9254ee5
-- title:
--   Root Model Line Semipositive
-- statement:
--   Definitions and structural lemmas for Root Model Line Semipositive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RootModelLineSemipositive.lean

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
namespace RootFieldNumerics
section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end
end RootFieldNumerics


