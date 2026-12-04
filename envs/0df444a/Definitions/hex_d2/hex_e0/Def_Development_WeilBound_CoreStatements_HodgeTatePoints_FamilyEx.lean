-- Prove2me | Definitions.hex_d2.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamilyEx
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_FamilyEx
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:59:33.840135+00:00
-- url     : https://prove2.me/theorems/d2e035c5-40d4-504c-934d-79e8858d45ee
-- title:
--   Family Ex
-- statement:
--   Definitions and structural lemmas for Family Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamilyEx.lean

import Definitions.hex_5e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMapOfCancel
import Definitions.hex_97.hex_ce.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdAffine
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Definitions.hex_8d.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CocpMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace PositivityTheory.HtPt.Cf
end PositivityTheory.HtPt.Cf


