-- Prove2me | Definitions.hex_eb.hex_1f.Def_Tile_Construction_Prefix_ProbeTailRouteProbeGeom
-- name    : Tile_Construction_Prefix_ProbeTailRouteProbeGeom
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-24T14:53:32.065071+00:00
-- url     : https://prove2.me/theorems/eb1f6afc-9e9e-4824-966a-02e2564a9ce0
-- title:
--   Tile.Construction.Prefix.ProbeTailRouteProbeGeom
-- statement:
--   Geometry of the PROBE station polylines (P5T, step 4).
--
--   Definition layer of module `Tile.Construction.Prefix.ProbeTailRouteProbeGeom` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailRouteProbeGeom.lean

import Definitions.hex_3c.hex_ca.Def_Tile_Construction_Prefix_ProbeTailRouteProbeGeomCore
import Definitions.hex_f5.hex_dd.Def_Tile_Construction_Prefix_StockProbeLabels_grp

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.Construction.Prefix.ProbeNativeReturn (Pt toward returnPoints returnPoint predecessor successor)

open Tile.Construction.Prefix.ProbeStore (sourceStoreY)

open Tile.Construction.Prefix.ProbeStationShift (northShift crossesDown crossesIn)

open Tile.Construction.Prefix.ProbeGuide (guidePoints thisPoint prevPoint nextPoint sourcePoint)

theorem northShift_cp (y : ℤ) (a : Pt) : northShift y (cp a) = cp (shPt y a) := by
  obtain ⟨x, y', z⟩ := a
  by_cases h : y ≤ y' <;> simp [northShift, cp, shPt, pos, h]

/-- The shifted cell of return tile `i`. -/
def rcell (p w : Bool) (i : ℕ) : Position 3 := cp (shPt (sourceStoreY w) (rpt p w i))

end Tile.Construction.Prefix.ProbeTailRouteProbeGeom


