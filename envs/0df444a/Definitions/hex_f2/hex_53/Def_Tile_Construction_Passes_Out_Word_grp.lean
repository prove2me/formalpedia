-- Prove2me | Definitions.hex_f2.hex_53.Def_Tile_Construction_Passes_Out_Word_grp
-- name    : Tile_Construction_Passes_Out_Word_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:25:49.044384+00:00
-- url     : https://prove2.me/theorems/f253d607-9c9f-44dc-a40d-e6454b63d956
-- title:
--   Passes.Out.Word and 4 more modules
-- statement:
--   Definition layer of 5 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Cbp.InstalledContracts`, `Tile.Construction.Passes.Fup.FanJForm`, `Tile.Construction.Passes.Lift.SemanticSchedule`, `Tile.Construction.Passes.Fup.RouteShift`, `Tile.Construction.Passes.Out.Word`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/InstalledContracts.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/FanJForm.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/SemanticSchedule.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/RouteShift.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/Word.lean

import Definitions.hex_43.hex_fe.Def_Tile_Construction_Select_BF3eOut_part2
import Definitions.hex_4f.hex_38.Def_Tile_Construction_Select_BF2oOut_part2
import Definitions.hex_67.hex_5c.Def_Tile_Construction_Select_BF2eOut_part2
import Definitions.hex_89.hex_04.Def_Tile_Construction_Select_BF1eOut_part2
import Definitions.hex_6c.hex_89.Def_Tile_Construction_Platform_StaticContracts
import Definitions.hex_29.hex_2b.Def_Tile_Construction_Prefix_PrefixReader
import Definitions.hex_bc.hex_c7.Def_Tile_Construction_Passes_Fup_Stock
import Definitions.hex_73.hex_13.Def_Tile_Construction_Passes_Fup_Tables

-- source: Tile.Construction.Passes.Cbp.InstalledContracts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledContracts

open Tile.Construction.Platform.StaticContracts

/-- C2's installed header facts used by the M1/M2 reverse sequence: no
installed option targets a header index, and an installed path from a header
that ends at a header index is empty and ends at that header. -/
def InstalledHeaderFacts : Prop :=
  (∀ (side : Fin 4) (odd : Bool) (state : Nat) (read written : Bool) (next : Nat),
    InstalledCbp.Edge side odd state read written next → 4 ≤ next) ∧
  (∀ (side : Fin 4) (odd : Bool) (header : InstalledCbp.Header) (finish : Nat)
    (input output : List Bool),
    InstalledCbp.Path side odd header.index input output finish → finish < 4 →
      input = [] ∧ output = [] ∧ finish = header.index)

end Tile.Construction.Passes.Cbp.InstalledContracts



end

-- source: Tile.Construction.Passes.Fup.FanJForm
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanJForm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver

open Tile.Construction.Travel.TdnJ (oneTileSystem)

section FUP

open Tile.Construction.Passes.Fup.PieceGenerated

/-- A FUP stock tile (any member works: only its receivers are used below,
via `refFup_glue`/`refFup_tileSet`). -/
def refFupTile : PhysicalTile 3 Label := inventoryTileAt 0

theorem refFupTile_mem : refFupTile ∈ tileSet := inventoryTileAt_mem 0 (by decide)

/-- **The FUP reference system**: the FUP stock and physics, one-tile seed.
Only its receivers (`incomingTiles`, a function of stock and physics) are
used. -/
def refFup : System 3 Label := oneTileSystem physics tileSet refFupTile refFupTile_mem

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

end FUP

end Tile.Construction.Passes.Fup.FanJForm



end

-- source: Tile.Construction.Passes.Lift.SemanticSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticSchedule

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.PrefixReader

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Station

open Tile.Construction.Passes.Lift.SemanticWord

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

def pass (T : System 3 String) (v : Position 3) :
    QState → List Bool → List T.Placement
  | _, [] => []
  | q, b :: w =>
      station T (v + q6serDriver.origin w.length) (sourceState q) b ++
        pass T v (qdelta q b).2 w

end

end Tile.Construction.Passes.Lift.SemanticSchedule



end

-- source: Tile.Construction.Passes.Fup.RouteShift
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.TypedTables (stationT)

/-- The launch `zm` exception is harmless at `e` with blockers `occupied`: either `e` is not
a launch tile or its `zm` neighbour is a blocker. -/
def excCoveredB (occupied : List Cell) (e : Entry) : Bool :=
  (e.row != launchRow 0 false && e.row != launchRow 0 true) ||
    decide (cellNbr e.cell zm ∈ occupied)

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Out.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.Word

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Encoding.SideEncoder (Mark)

/-- The certified OUT table of `cbpData side odd`. -/
def outTable : Fin 4 → Bool → BFOutTable
  | 0, false => BF.outTable
  | 0, true => BF0o.outTable
  | 1, false => BF1e.outTable
  | 1, true => BF1o.outTable
  | 2, false => BF2e.outTable
  | 2, true => BF2o.outTable
  | 3, false => BF3e.outTable
  | 3, true => BF3o.outTable

end Tile.Construction.Passes.Out.Word



end


