-- Prove2me | Definitions.hex_bd.hex_bf.Def_Tile_Construction_Passes_Out_LiftConsistent
-- name    : Tile_Construction_Passes_Out_LiftConsistent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:03:06.758731+00:00
-- url     : https://prove2.me/theorems/bdbf7e79-fbaa-5d5f-9347-799fe19a8038
-- title:
--   Tile.Construction.Passes.Out.LiftConsistent
-- statement:
--   ## Exact source-list membership, no tile substitution ### -/.
--
--   Definition layer of module `Tile.Construction.Passes.Out.LiftConsistent` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/LiftConsistent.lean

import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
import Definitions.hex_97.hex_83.Def_Tile_Construction_Chain_LiftOutBox

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

/-- Original BF source-site projection, AFTER the real odd elbow.
Only kinds are forgotten; no emitted source tile is altered. -/
def outSites (side : Fin 4) (odd b bp : Bool) :
    List Tile.Construction.Passes.Lift.Lift1J.Pt :=
  ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).map fun sl =>
    (sl.1 0, sl.1 1, sl.1 2)

/-- Original sheared LIFT station position template at flipped parity.
The checked station_template theorem supplies its actual-source equality. -/
def liftSites (odd b wb : Bool) : List Tile.Construction.Passes.Lift.Lift1J.Pt :=
  Tile.Construction.Chain.LiftOutBox.liftSt (!odd) b wb

/-- The LIFT station corners: those of `Tile.Construction.Chain.ShearRule.stationTurnsD 7`, with the
TDNK store column (`x = -1` odd, `0` even), start row (`y = 3` reading `1`, `-1` reading `0`) and
store top (`y = 17` writing `1`, `19` writing `0`) written out. -/
def liftCorners (odd b w : Bool) : List (ℤ × ℤ × ℤ) :=
  let x₀ : ℤ := if odd then -1 else 0
  let ys : ℤ := if b then 3 else -1
  let top : ℤ := if w then 17 else 19
  let r : ℤ := if b then 2 else 0
  [(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, r, 0), (1, r, 0), (1, ys, 0),
    (x₀, ys, 0), (x₀, ys, 2), (x₀, 13, 2), (x₀, 13, 9), (x₀, top, 9)] ++
  (if odd then
    [(-1, top, 8), (2, top, 8), (2, top, 7), (4, top, 7), (4, top, 10),
      (4, 20, 10), (5, 20, 10), (5, 12, 10), (5, 12, 3), (5, 1, 3), (5, 1, 0)]
  else
    [(2, top, 9), (2, top, 7), (3, top, 7)] ++ (if w then [(3, 19, 7)] else []) ++
      [(3, 19, 10), (3, 12, 10), (3, 12, 3), (3, 1, 3), (3, 1, 0)]) ++
  [(12, 1, 0), (12, 6, 0), (12, 6, 7), (31, 6, 7), (31, 9, 7), (31, 9, 6), (31, 7, 6),
    (26, 7, 6), (26, 7, 0), (26, 1, 0), (31, 1, 0)]

/-- Extract only cells that could possibly participate in an OUT/LIFT
intersection under the required +17 shift. -/
def outHigh (side : Fin 4) (odd b bp : Bool) :
    List Tile.Construction.Passes.Lift.Lift1J.Pt :=
  (outSites side odd b bp).filter (fun u => decide (16 ≤ u.2.1))

def liftLow (odd b wb : Bool) :
    List Tile.Construction.Passes.Lift.Lift1J.Pt :=
  (liftSites odd b wb).filter (fun v => decide (v.2.1 ≤ 3))

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Chain.LiftOutBox

def nextWord (w : WordVersion) (side : Fin 4)
    (odd : Bool) (ex : OutExit w side odd) : WordVersion :=
  w.write ((SourcePiece.bterm w side odd ex).output)

def emittedLiftRoute (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (f : NativeFrame) :
    List StringMove :=
  (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
    (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key w.bits.length)).map
       (fun m => (m.1, plainTile f.turn m.2))

end Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

def emittedLiftStations (w : WordVersion) (p :
    Tile.Construction.Passes.Delay.Control.Parity)
    (f : NativeFrame) : List StringMove :=
  (Tile.Construction.Passes.Lift.PaintLiftStation.stationsAt p
      Tile.Construction.Passes.Lift.Lft1Control.initial 0 w.bits).map
    (fun m => (m.1,plainTile f.turn m.2))

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headC cellsM)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermStations

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.Construction.Passes.Out.BtermLiftJ

def nextY (e : Pt) : Pt := (e.1,e.2.1+17,e.2.2)

def highCells (cs : List Pt) : List Pt :=
  cs.filter (fun c => decide (16 ≤ c.2.1))

def lowLift (odd b bp : Bool) : List Pt :=
  (liftSites odd b bp).filter (fun e => decide (e.2.1 ≤ 8))

def leaf (cs : List Pt) (delta : Nat) (odd b bp : Bool) : Bool :=
  (highCells cs).all fun c => (lowLift odd b bp).all fun e =>
    decide (c + sh delta ≠ nextY e)

/-- `leaf` with the LIFT sites read off the LIFT station corners. -/
def leafC (cs : List Pt) (delta : Nat) (odd b bp : Bool) : Bool :=
  (highCells cs).all fun c =>
    ((Tile.Geometry.Segments.polyline (liftCorners (!odd) b bp)).filter
      (fun e => decide (e.2.1 ≤ 8))).all fun e => decide (c + sh delta ≠ nextY e)

/-- Exact emitted body geometry, excluding the reference LU. -/
def bodyCells (m : Nat) : List Pt :=
  tailC.map (· + sh (m+1)) ++
    ((segC .first).map (· + sh (m+1)) ++
      (segsC m ++ (headPiece.map Prod.fst).map (· + sh 0)))

end Tile.Construction.Passes.Out.LiftConsistent.BtermStations

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent


