-- Prove2me | Definitions.hex_6a.hex_80.Def_Tile_Construction_Prefix_StationRoute
-- name    : Tile_Construction_Prefix_StationRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:15:29.850147+00:00
-- url     : https://prove2.me/theorems/6a80152f-5755-53be-9709-ffbfe425d3e8
-- title:
--   Tile.Construction.Prefix.StationRoute
-- statement:
--   Typed odd-station route faces: designated input, output, and nothing else.
--
--   Definition layer of module `Tile.Construction.Prefix.StationRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationRoute.lean

import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL occAtG)

abbrev route (s : State) (b : Bool) : List (PhysicalMove 3 Label) := stationPiece true s b

abbrev idx : PortIndex 3 Label := canonicalIndex SL.tileSet

theorem len_gt (s : State) (b : Bool) : 8 < (route s b).length := by
  simp [route, stationPiece, nativePiece, readerPiece]

/-- The EN branch face not taken at read bit `b`. -/
def enOther (b : Bool) : Direction 3 := if b then ym else yp

end Tile.Construction.Prefix.StationRoute


