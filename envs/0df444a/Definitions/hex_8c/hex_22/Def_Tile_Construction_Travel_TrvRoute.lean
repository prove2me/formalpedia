-- Prove2me | Definitions.hex_8c.hex_22.Def_Tile_Construction_Travel_TrvRoute
-- name    : Tile_Construction_Travel_TrvRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:30:21.352168+00:00
-- url     : https://prove2.me/theorems/8c22dca1-c54f-44e2-bf3f-7924e7b7f42f
-- title:
--   Tile.Construction.Travel.TrvRoute
-- statement:
--   The exact source-occurrence grammar of the eleven patched R5 TRAVEL keyed.
--
--   Definition layer of module `Tile.Construction.Travel.TrvRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvRoute.lean

import Definitions.hex_72.hex_72.Def_Tile_Construction_Travel_TrvStation_grp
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

namespace Tile.Construction.Travel.TrvRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

def point (xs : List Pt) (i : Fin xs.length) : Pt := xs[i.val]'i.isLt

def prior (xs : List Pt) (producer : Pt) (i : Fin xs.length) : Pt :=
  if i.val = 0 then producer else point xs ⟨i.val - 1, by omega⟩

def serialTile (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) : PhysicalTile 3 String :=
  let here := point xs i
  let prev := prior xs producer i
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace :=
    if h : i.val + 1 < xs.length then
      some (Tile.Construction.Passes.Fan.StructuralGuide.toward here
        (point xs ⟨i.val + 1, h⟩), edge i.val)
    else finalPort
  fun e =>
    if e = Tile.Construction.Passes.Fan.StructuralGuide.toward here prev then
      some inLabel
    else match outFace with
      | some (d, g) => if e = d then some g else none
      | none => none

def serialPiece (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String)) :
    List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange xs.length).map fun i =>
    let q := point xs i
    (pos q.1 q.2.1 q.2.2, serialTile xs producer incoming edge finalPort i)

def keyed (k : Key) (base : String) : String := base ++ "#" ++ keyName k

def routeLabel (k : Key) (family : String) (fields : List String) : String :=
  keyed k ("c43-r1-" ++ family ++ "[" ++ String.intercalate "," fields ++ "]")

def resetStart (p : Parity) (k : Key) : String :=
  "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ keyName k ++ "]"

def tailEdge (p : Parity) (k : Key) (i : Nat) : String :=
  routeLabel k "edge" ["tail", paritySpell p, toString i]

def tailFork (p : Parity) (k : Key) : String :=
  routeLabel k "reset-tail-fork" [paritySpell p]

def lowerStart (p : Parity) (k : Key) (first : Bool) : String :=
  routeLabel k "reset-lower"
    [paritySpell p, if first then "first" else "middle"]

def lowerEdge (p : Parity) (k : Key) (first : Bool) (i : Nat) : String :=
  routeLabel k "edge"
    ["lower", paritySpell p, if first then "first" else "middle", toString i]

def westIn (p : Parity) (k : Key) : String :=
  routeLabel k "reset-west-in" [paritySpell p]

def westEdge (p : Parity) (k : Key) (i : Nat) : String :=
  routeLabel k "edge" ["west", paritySpell p, toString i]

def westArrive (p : Parity) (k : Key) : String :=
  routeLabel k "reset-arrive" [paritySpell p]

def upperStart (p : Parity) (k : Key) : String :=
  routeLabel k "reset-upper" [paritySpell p]

def headEdge (p : Parity) (k : Key) (i : Nat) : String :=
  routeLabel k "edge" ["head", paritySpell p, toString i]

def boolParity : Parity → Bool
  | .even => false
  | .odd => true

def delayMode : Mode → Tile.Construction.Passes.Delay.Control.Mode
  | .D => .D
  | .T => .T

def tdmMode : Mode → Tile.Construction.Passes.Tdm.Core.Mode
  | .D => false
  | .T => true

def trvLaunch (p : Parity) (mu : Mode) : String :=
  northPortSpell (.lo p (initial mu) 3)

def delayLaunch (p : Parity) (mu : Mode) : String :=
  Tile.Construction.Passes.Delay.NorthSpelling.spell (delayMode mu)
    (.lo p Tile.Construction.Passes.Delay.Control.initial 3)

def tdmLaunch (p : Parity) (mu : Mode) : String :=
  Tile.Construction.Passes.Tdm.North.lo ⟨0, by decide⟩
    (tdmMode mu) (boolParity p) 3

def tdnLaunch (p : Parity) (pass : Nat) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++
    paritySpell p ++ ":kTDN." ++ toString pass ++ ",3]]]"

/-- Exact receiver launch exposed by `lift.py:launch_for` at opposite
parity.  The source TDN key numbers 0/1/3 launch passes 1/4/10. -/
def nextLaunch (p : Parity) : Key → String
  | .contD | .nextD => trvLaunch p.flip .D
  | .contT | .nextT => trvLaunch p.flip .T
  | .delayD => delayLaunch p.flip .D
  | .delayT => delayLaunch p.flip .T
  | .tdmD => tdmLaunch p.flip .D
  | .tdmT => tdmLaunch p.flip .T
  | .tdn0 => tdnLaunch p.flip 1
  | .tdn1 => tdnLaunch p.flip 4
  | .tdn3 => tdnLaunch p.flip 10

def tailPiece (p : Parity) (k : Key) (x : Int) :
    List (Position 3 × PhysicalTile 3 String) :=
  serialPiece (tailPoints x 0 false) (x, 1, 0) (resetStart p k)
    (tailEdge p k) (some (xm, tailFork p k))

def tailForkTile (p : Parity) (k : Key) : PhysicalTile 3 String := fun e =>
  if e = xp then some (tailFork p k)
  else if e = zm then some (lowerStart p k true)
  else if e = zp then some (upperStart p k)
  else none

def lowerPiece (p : Parity) (k : Key) (first : Bool) (x : Int) :
    List (Position 3 × PhysicalTile 3 String) :=
  serialPiece (lowerPoints x 0 first) (x, 8, 5) (lowerStart p k first)
    (lowerEdge p k first) (some (xm, westIn p k))

def westTile (p : Parity) (k : Key) (i : Fin 30) : PhysicalTile 3 String := fun e =>
  let incoming := if i.val = 0 then westIn p k else westEdge p k (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then westEdge p k i.val else westArrive p k
  if e = xp then some incoming else if e = xm then some outgoing else none

def westPiece (p : Parity) (k : Key) (x : Int) :
    List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange 30).map fun i =>
    (pos (x - 2 - (i.val : Int)) 8 5, westTile p k i)

def middleForkTile (p : Parity) (k : Key) : PhysicalTile 3 String := fun e =>
  if e = xp then some (westArrive p k)
  else if e = zm then some (lowerStart p k false)
  else if e = zp then some (upperStart p k)
  else none

def headPiece (p : Parity) (k : Key) :
    List (Position 3 × PhysicalTile 3 String) :=
  serialPiece (headPoints (-1) 0) (-1, 8, 5) (upperStart p k)
    (headEdge p k) (some (zp, nextLaunch p k))

def segmentPiece (p : Parity) (k : Key) (first : Bool) (j : Nat) :
    List (Position 3 × PhysicalTile 3 String) :=
  let x : Int := 32 * (j : Int) - 1
  lowerPiece p k first x ++ westPiece p k x ++
    [(pos (x - 32) 8 5, middleForkTile p k)]

def routePiece (p : Parity) (k : Key) (n0 : Fin 5) :
    List (Position 3 × PhysicalTile 3 String) :=
  let n := n0.val + 1
  let xLast : Int := 32 * (n : Int) - 1
  tailPiece p k xLast ++ [(pos xLast 8 5, tailForkTile p k)] ++
    ((List.range n).reverse.flatMap fun i =>
      let j := i + 1
      segmentPiece p k (decide (j = n)) j) ++
    headPiece p k

abbrev RouteIndex :=
  Sigma fun x : Parity × Key × Fin 5 => Fin (routePiece x.1 x.2.1 x.2.2).length

def routeTile (i : RouteIndex) : PhysicalTile 3 String :=
  ((routePiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

opaque routeIndexFintype : Fintype RouteIndex := inferInstance

def routeFamily : Tile.Construction.Family.Family String where
  Index := RouteIndex
  fintype := routeIndexFintype
  gen := routeTile

end Tile.Construction.Travel.TrvRoute


