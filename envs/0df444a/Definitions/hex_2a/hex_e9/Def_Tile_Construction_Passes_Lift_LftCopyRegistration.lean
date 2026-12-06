-- Prove2me | Definitions.hex_2a.hex_e9.Def_Tile_Construction_Passes_Lift_LftCopyRegistration
-- name    : Tile_Construction_Passes_Lift_LftCopyRegistration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:42:33.908992+00:00
-- url     : https://prove2.me/theorems/2ae9305d-bcee-5496-9f95-99a58b002d9b
-- title:
--   Tile.Construction.Passes.Lift.LftCopyRegistration
-- statement:
--   Original whole-pass LIFT1/COPY source registration. The actual source.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.LftCopyRegistration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/LftCopyRegistration.lean

import Definitions.hex_8b.hex_43.Def_Tile_Construction_Travel_TrvRouteAdmitted_grp
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

def framed (turn : Fin 4) (moves : List StringMove) : List StringMove :=
  moves.map fun m => (m.1,plainTile turn m.2)

end Tile.Construction.Passes.Lift.LftCopyRegistration

namespace Tile.Construction.Passes.Lift.LftCopyRegistration.Coordinates

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Travel.TrvStationOrient (rot)

/-- Direction pullback changes coordinates only: every original label and
all six faces of the same candidate tile remain present. -/
def pull (turn : Fin 4) (tile : PhysicalTile 3 String) : PhysicalTile 3 String :=
  fun d => tile (rot turn d)

/-- The auxiliary system uses precisely the image of the current inventory,
with its original glue. Its one-tile seed is irrelevant to local fibres. -/
noncomputable def system (S : System 3 String) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet) : System 3 String :=
  Tile.Construction.Travel.TdnJ.oneTileSystem S.glue (S.tileSet.image (pull turn))
    (pull turn anchor) (Finset.mem_image.mpr ⟨anchor,member,rfl⟩)

end Tile.Construction.Passes.Lift.LftCopyRegistration.Coordinates

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

end Tile.Construction.Passes.Lift.LftCopyRegistration

namespace Tile.Construction.Passes.Lift.LftCopyRegistration.StationGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent ents tag spellG spellG2 inLab relabel)

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Travel.TrvStationOrient (rot)

end Tile.Construction.Passes.Lift.LftCopyRegistration.StationGeometry

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

end Tile.Construction.Passes.Lift.LftCopyRegistration

namespace Tile.Construction.Passes.Lift.LftCopyRegistration.RouteGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Lift.Lift1RouteJ

/-- Only the prospective terminal reference tile is replaced. Every emitted
producer keeps its original full source tile and all blank faces. -/
noncomputable def tileMap (turn : Fin 4) (spell : LR → String)
    (terminal : PhysicalTile 3 String) (t : PhysicalTile 3 LR) : PhysicalTile 3 String :=
  Coordinates.pull turn (plainTile turn (if t=luTileR then
      terminal else Tile.Construction.Passes.Lift.Lift1J.relabel spell t))

end Tile.Construction.Passes.Lift.LftCopyRegistration.RouteGeometry

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

def copyTerminal (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool) :
    PhysicalTile 3 String :=
  if pass.val=0 then Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 1 mode else
    Tile.Construction.Travel.TrvReader.readerTile p.flip
        (Tile.Construction.Travel.TrvControl.initial (if mode then .T else .D)) false .lu

/-- The source's complete LIFT1 station prefix, retaining every semantic
state of the original driver and its suffix-indexed positions. -/
def liftStations (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    List StringMove :=
  Tile.Construction.Passes.Lift.Lift1J.passMoves
    (Tile.Construction.Passes.Lift.Lift1J.liftDriver (Tile.Construction.Passes.Lift.Lift1J.relabel
        Tile.Construction.Passes.Lift.Lift1J.spellG) p
      (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)))
    Tile.Construction.Passes.Lift.Lft1Control.initial word.bits

def liftEnd (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (state : Tile.Construction.Passes.Lift.Lft1Control.State)
    (bit : Bool) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (final : Bool) :
        StringMove :=
  if final then
    (Tile.Construction.Passes.Out.BtermLiftJ.P (31,2,0),
        Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p key
      (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT))
  else (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1),
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
        (Tile.Construction.Passes.Lift.Lft1Control.step state bit) false .lu)

def copyEnd (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode final : Bool) : StringMove :=
  if final then
    (Tile.Construction.Passes.Out.BtermLiftJ.P (31,2,0),
        Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile p pass mode
      (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT))
  else (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1),
          Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mode)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Platform.Construction.simulator

end Tile.Construction.Passes.Lift.LftCopyRegistration


