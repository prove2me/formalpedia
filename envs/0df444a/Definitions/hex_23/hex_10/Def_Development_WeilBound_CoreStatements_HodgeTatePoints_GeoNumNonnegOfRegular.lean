-- Prove2me | Definitions.hex_23.hex_10.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeoNumNonnegOfRegular
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_GeoNumNonnegOfRegular
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:53.154543+00:00
-- url     : https://prove2.me/theorems/23103df2-5821-426d-ac41-cee39a42a4ab
-- title:
--   Geo Num Nonneg Of Regular
-- statement:
--   Definitions and structural lemmas for Geo Num Nonneg Of Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeoNumNonnegOfRegular.lean

import Mathlib
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_ee.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSectionNef
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Theorems.hex_c2.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_comap_map_eq_b61ea525f670
import Theorems.hex_d5.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_ker_red_0b1d28022722

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.Bridge.GeoNum (red red_surjective ker_red comap_map_eq quotEquiv)
namespace PositivityTheory.HtPt.Gf
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
end PositivityTheory.HtPt.Gf


