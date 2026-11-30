-- Prove2me | Definitions.hex_1e.hex_9f.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ICycle
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ICycle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:13:25.158734+00:00
-- url     : https://prove2.me/theorems/1e9fca7b-0a04-4bc7-a87f-d3d1bf3addf8
-- title:
--   ICycle
-- statement:
--   Definitions and structural lemmas for ICycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ICycle.lean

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


