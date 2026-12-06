-- Prove2me | Definitions.hex_5b.hex_34.Def_Tile_Construction_Passes_Lift_Lft1Shear
-- name    : Tile_Construction_Passes_Lift_Lft1Shear
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:23:47.492711+00:00
-- url     : https://prove2.me/theorems/5b34de23-d68c-4608-ba57-ea0a23165a0a
-- title:
--   Tile.Construction.Passes.Lift.Lft1Shear
-- statement:
--   Ordered LIFT_1 pass and source +7 shear.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.Lft1Shear` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lft1Shear.lean

import Definitions.hex_b3.hex_39.Def_Tile_Construction_Passes_Tdn_Route_grp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Shear

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

abbrev Move := Position 3 × PhysicalTile 3 String

/-- Source `row.Tile` face replacement. -/
def setFace (t : PhysicalTile 3 String) (d : Direction 3)
    (g : Option String) : PhysicalTile 3 String :=
  fun e => if e = d then g else t e

/-- The `fam_tag="lft"` branch of `lift.py:shear`. -/
def shearLabel (crossed : String) (k : Nat) : String :=
  "c43-r1-shear[lft," ++ crossed ++ "," ++ toString k ++ "]"

def shifted (m : Move) : Move :=
  (pos (m.1 0) (m.1 1) (m.1 2 + if 13 ≤ m.1 1 then 7 else 0), m.2)

def crossesUp (a b : Move) : Bool :=
  decide (a.1 1 < 13 ∧ 13 ≤ b.1 1)

def crossesDown (a b : Move) : Bool :=
  decide (13 ≤ a.1 1 ∧ b.1 1 < 13)

/-- The source asks for the old edge glue and asserts it exists. A missing
glue is rendered visibly so source/frozen comparison catches a bad path. -/
def crossedGlue (a : Move) (up : Bool) : String :=
  (a.2 (if up then yp else ym)).getD "<missing-crossing>"

/-- One of seven +7 bridge tiles, with labels `k` and `k+1`. -/
def bridgeTile (crossed : String) (up : Bool) (k : Fin 7) :
    PhysicalTile 3 String :=
  let incoming := if up then (if k.val = 0 then ym else zm)
                  else (if k.val = 0 then yp else zp)
  let outgoing := if up then zp else zm
  fun d =>
    if d = incoming then some (shearLabel crossed k.val)
    else if d = outgoing then some (shearLabel crossed (k.val + 1))
    else none

def bridgeMoves (a b : Move) (crossed : String) (up : Bool) : List Move :=
  (List.finRange 7).map fun k =>
    (pos (b.1 0) (b.1 1)
      (a.1 2 + if up then (k.val : Int) else -(k.val : Int)),
      bridgeTile crossed up k)

def beforeBridge (a : Move) (crossed : String) (up : Bool) : Move :=
  (a.1, setFace a.2 (if up then yp else ym) (some (shearLabel crossed 0)))

def afterBridge (b : Move) (crossed : String) (up : Bool) : Move :=
  (b.1, setFace
    (setFace b.2 (if up then ym else yp) none)
    (if up then zm else zp) (some (shearLabel crossed 7)))

/-- Stateful list traversal corresponding to the source's `out[-1]` edit.
The previous original move supplies the crossed glue; the previous shifted
move may already carry an incoming bridge edit. -/
def shearGo (oldPrev shiftedPrev : Move) : List Move → List Move
  | [] => [shiftedPrev]
  | cur :: rest =>
      let next := shifted cur
      if crossesUp oldPrev cur then
        let g := crossedGlue oldPrev true
        beforeBridge shiftedPrev g true ::
          bridgeMoves shiftedPrev next g true ++
          shearGo cur (afterBridge next g true) rest
      else if crossesDown oldPrev cur then
        let g := crossedGlue oldPrev false
        beforeBridge shiftedPrev g false ::
          bridgeMoves shiftedPrev next g false ++
          shearGo cur (afterBridge next g false) rest
      else
        shiftedPrev :: shearGo cur next rest

/-- Source-order +7 shear of an arbitrary positioned serial sequence. -/
def shearMoves : List Move → List Move
  | [] => []
  | first :: rest => shearGo first (shifted first) rest

/-- Place a source station at the pass's `32*i` x offset. -/
def stationAt (p : Parity) (s : State) (b : Bool) (i : Nat) : List Move :=
  (stationPiece p s b).map fun (q, t) =>
    (pos (q 0 + 32 * (i : Int)) (q 1) (q 2), t)

/-- Ordered station sequence and final semantic state for a bit word. -/
def stationRun (p : Parity) : State → Nat → List Bool → List Move × State
  | s, _, [] => ([], s)
  | s, i, b :: bs =>
      let rest := stationRun p (step s b) (i + 1) bs
      (stationAt p s b i ++ rest.1, rest.2)

def finalRouteKey (s : State) : Option RouteKey :=
  match finalKey s with
  | some .D => some .D
  | some .T => some .T
  | _ => none

/-- Source order before shearing for an arbitrary bit word. The route length
is the actual station count, not the five representative stock lengths. -/
def orderedPass (p : Parity) (k : RouteKey)
    (bits : List Bool) : List Move :=
  (stationRun p initial 0 bits).1 ++ routePieceN p k bits.length

/-- The whole source LIFT_1 pass receives one shear after concatenation. -/
def shearedPass (p : Parity) (k : RouteKey)
    (bits : List Bool) : List Move :=
  shearMoves (orderedPass p k bits)

/-- The source stock separately enumerates every reachable state/input
station, including states absent from words of at most five bits. -/
def shearedStationPiece (p : Parity) (s : State) (b : Bool) : List Move :=
  shearMoves (stationPiece p s b)

def shearedRoutePiece (p : Parity) (k : RouteKey) (n0 : Fin 5) : List Move :=
  shearMoves (routePiece p k n0)

abbrev StationIndex :=
  Sigma fun q : Parity × State × Bool =>
    Fin (shearedStationPiece q.1 q.2.1 q.2.2).length

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def shearedStationFamily : Tile.Construction.Family.Family String where
  Index := StationIndex
  fintype := stationIndexFintype
  gen i := ((shearedStationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

abbrev RouteIndex :=
  Sigma fun q : Parity × RouteKey × Fin 5 =>
    Fin (shearedRoutePiece q.1 q.2.1 q.2.2).length

opaque routeIndexFintype : Fintype RouteIndex := inferInstance

def shearedRouteFamily : Tile.Construction.Family.Family String where
  Index := RouteIndex
  fintype := routeIndexFintype
  gen i := ((shearedRoutePiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

def lift1Family : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.union shearedStationFamily shearedRouteFamily

end Tile.Construction.Passes.Lift.Lft1Shear


