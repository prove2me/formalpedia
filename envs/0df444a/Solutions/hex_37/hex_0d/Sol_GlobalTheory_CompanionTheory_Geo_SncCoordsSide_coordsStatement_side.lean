-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Geo.SncCoordsSide.coordsStatement_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:44:23.779759+00:00
-- url     : https://prove2.me/submissions/32b8c91d-e8af-460a-beaa-9f4c1900f8c5

import Mathlib
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_cf.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSncCoordsOfLocal
import Definitions.hex_08.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsStatement
import Theorems.hex_8c.hex_7d.Thm_GlobalTheory_CompanionTheory_Geo_SncCoords_coordsStatement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Geo GlobalTheory.CompanionTheory.Geo.SncCoordsSide
namespace GlobalTheory.CompanionTheory.Geo.SncCoordsSide
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Geo.ResK.CoordsStatement :=
  GlobalTheory.CompanionTheory.Geo.SncCoords.coordsStatement
end GlobalTheory.CompanionTheory.Geo.SncCoordsSide
