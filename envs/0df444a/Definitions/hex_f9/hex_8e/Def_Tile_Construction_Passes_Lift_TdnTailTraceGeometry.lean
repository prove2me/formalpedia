-- Prove2me | Definitions.hex_f9.hex_8e.Def_Tile_Construction_Passes_Lift_TdnTailTraceGeometry
-- name    : Tile_Construction_Passes_Lift_TdnTailTraceGeometry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:53:53.0653+00:00
-- url     : https://prove2.me/theorems/f98e9621-1c1b-5fa1-be20-d1ebc01706da
-- title:
--   Tile.Construction.Passes.Lift.TdnTailTraceGeometry
-- statement:
--   The actual TDN trace in its station frame.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.TdnTailTraceGeometry` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/TdnTailTraceGeometry.lean

import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailTraceGeometry

open Tile.ATAM Tile.Geometry

/-- The common ordered local cells, including the terminal gate. -/
def cells (p b : Bool) (w : List Bool) : List Tile.Construction.Model.Scale.Pt :=
  Tile.Construction.Chain.TableEqsLiftPass.stationsOf
      (Tile.Construction.Passes.Tdn.KTables.stationCells p) w.length (b :: w) ++
    Tile.Construction.Chain.TableEqsLift.sxL (32 * (w.length : ℤ))
        (Tile.Construction.Passes.Tdn.KTables.prefixCells p) ++
    Tile.Construction.Chain.TableEqsLiftPass.segsOf (Tile.Construction.Passes.Tdn.KTables.segCells
        p) w.length (b :: w) ++ Tile.Construction.Passes.Tdn.KTables.headCells p

end Tile.Construction.Passes.Lift.TdnTailTraceGeometry


