-- Prove2me | Definitions.hex_12.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TIdeal
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TIdeal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:25:17.504742+00:00
-- url     : https://prove2.me/theorems/121b43ce-913f-5e65-922b-a77d80a50152
-- title:
--   TIdeal
-- statement:
--   Definitions and structural lemmas for TIdeal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TIdeal.lean

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
namespace PositivityTheory.UnitarySelfGeneration
end PositivityTheory.UnitarySelfGeneration


