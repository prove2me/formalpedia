-- Prove2me | Definitions.hex_c1.hex_91.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwOk
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwOk
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:09:44.660152+00:00
-- url     : https://prove2.me/theorems/c1919295-7700-5fbd-9f92-8a9800656574
-- title:
--   Tw Ok
-- statement:
--   Definitions and structural lemmas for Tw Ok, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwOk.lean

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_67.hex_19.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwMb
import Definitions.hex_ff.hex_17.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwSub
import Definitions.hex_11.hex_42.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwTate
import Definitions.hex_c2.hex_8b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace PositivityTheory.UnitarySelfGeneration
end PositivityTheory.UnitarySelfGeneration


