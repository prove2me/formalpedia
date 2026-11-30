-- Prove2me | Definitions.hex_e3.hex_63.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_GeoNumOneLin
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_GeoNumOneLin
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:19:18.593419+00:00
-- url     : https://prove2.me/theorems/e363c16b-743a-47d9-ba94-3d70bab304b6
-- title:
--   Geo Num One Lin
-- statement:
--   Definitions and structural lemmas for Geo Num One Lin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/GeoNumOneLin.lean

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
namespace LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
end LevelTowerAlt


