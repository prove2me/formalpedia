-- Prove2me | Definitions.hex_b3.hex_39.Def_Tile_Construction_Passes_Tdn_Route_grp
-- name    : Tile_Construction_Passes_Tdn_Route_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:13:34.777126+00:00
-- url     : https://prove2.me/theorems/b339ef4c-3acb-4b3f-8c45-e81b69fb8af3
-- title:
--   Passes.Tdn.Route and 17 more modules
-- statement:
--   Definition layer of 18 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Fan.Route`, `Tile.Construction.Passes.Lift.Lft1Guide`, `Tile.Construction.Passes.Delay.Guide`, `Tile.Construction.Passes.Delay.Route`, `Tile.Construction.Passes.Tdm.ForkFamily`, `Tile.Construction.Passes.Delay.Return`, `Tile.Construction.Passes.Tdn.GuideFork`, `Tile.Construction.Passes.Tdm.RouteFamily`, `Tile.Construction.Passes.Delay.DepositRepairGeometry`, `Tile.Construction.Passes.Lift.Lft1Route`, `Tile.Construction.Passes.Lift.Lft1Return`, `Tile.Construction.Passes.Delay.Station`, `Tile.Construction.Passes.Tdm.StationShear`, `Tile.Construction.Passes.Tdm.RouteShear`, `Tile.Construction.Passes.Lift.Lft1Station`, `Tile.Construction.Passes.Delay.Inventory`, `Tile.Construction.Passes.Tdm.PassFamily`, `Tile.Construction.Passes.Tdn.Route`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Route.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lft1Guide.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Guide.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Route.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/ForkFamily.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Return.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/GuideFork.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/RouteFamily.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositRepairGeometry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lft1Route.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lft1Return.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Station.lean and 6 more modules

import Definitions.hex_9e.hex_2d.Def_Tile_Construction_Passes_Delay_Reader
import Definitions.hex_b0.hex_8a.Def_Tile_Construction_Passes_Tdn_Station
import Definitions.hex_eb.hex_6e.Def_Tile_Construction_Passes_Tdm_GuideFamily
import Definitions.hex_3d.hex_00.Def_Tile_Construction_Passes_Delay_NorthSpelling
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Init.Core
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs

-- source: Tile.Construction.Passes.Fan.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

def point (xs : List Pt) (i : Fin xs.length) : Pt := xs[i.val]'i.isLt

def prior (xs : List Pt) (producer : Pt) (i : Fin xs.length) : Pt :=
  if i.val = 0 then producer else point xs ⟨i.val - 1, by omega⟩

/-- One serial source row. The final outgoing face is supplied separately;
the head's last row has none. -/
def serialTile (xs : List Pt) (producer : Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) : PhysicalTile 3 Label :=
  let here := point xs i
  let prev := prior xs producer i
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace :=
    if h : i.val + 1 < xs.length then
      some (toward here (point xs ⟨i.val + 1, h⟩), edge i.val)
    else finalPort
  fun e =>
    if e = toward here prev then some inLabel
    else match outFace with
      | some (d, g) => if e = d then some g else none
      | none => none

def serialPiece (xs : List Pt) (producer : Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label)) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange xs.length).map fun i =>
    let q := point xs i
    (pos q.1 q.2.1 q.2.2, serialTile xs producer incoming edge finalPort i)

def tailPoints (x : Int) : List Pt :=
  (polyline [(x,2,0), (x,2,5), (x+1,2,5), (x+1,8,5), (x,8,5)]).dropLast

def tailPiece (p : Parity) (x : Int) :
    List (Position 3 × PhysicalTile 3 Label) :=
  serialPiece (tailPoints x) (x,1,0) (.resetStart p .live)
    (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork))

def tailForkTile (p : Parity) : PhysicalTile 3 Label := fun e =>
  if e = xp then some (.route p .tailFork)
  else if e = zm then some (.route p (.lowerStart true))
  else if e = zp then some (.route p .upperStart)
  else none

def lowerCorners (first : Bool) (x : Int) : List Pt :=
  let my : Int := if first then 18 else 19
  let mz : Int := if first then 1 else 0
  let start := [(x,8,4), (x,9,4), (x-1,9,4), (x-1,9,9),
                (x-1,my,9), (x-1,my,mz), (x,my,mz)]
  if first then
    start ++ [(x+1,my,1), (x+1,my,-3), (x-1,my,-3),
      (x-1,my,-20), (x,my,-20), (x+1,my,-20),
      (x+1,my,-24), (x-1,my,-24), (x-1,my,-41),
      (x,my,-41), (x+1,my,-41), (x+1,my,-44),
      (x+1,12,-44), (x+1,12,-2), (x-1,12,-2),
      (x-1,8,-2), (x-1,8,5)]
  else
    start ++ [(x,my,-3), (x-1,my,-3), (x-1,my,-21),
      (x,my,-21), (x,my,-24), (x-1,my,-24),
      (x-1,my,-42), (x,my,-42), (x,my,-44),
      (x,12,-44), (x,12,-2), (x-1,12,-2),
      (x-1,8,-2), (x-1,8,5)]

def lowerPoints (first : Bool) (x : Int) : List Pt :=
  polyline (lowerCorners first x)

def lowerPiece (p : Parity) (first : Bool) (x : Int) :
    List (Position 3 × PhysicalTile 3 Label) :=
  serialPiece (lowerPoints first x) (x,8,5)
    (.route p (.lowerStart first))
    (fun k => .route p (.lowerEdge first k))
    (some (xm, .west p .entrance))

def westRoutePiece (p : Parity) (x : Int) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 30).map fun i =>
    (pos (x - 2 - (i.val : Int)) 8 5, westTile p i)

def middleForkTile (p : Parity) : PhysicalTile 3 Label := fun e =>
  if e = xp then some (.west p .arrive)
  else if e = zm then some (.route p (.lowerStart false))
  else if e = zp then some (.route p .upperStart)
  else none

def headFirstCorners (x : Int) : List Pt :=
  [(x,8,6), (x-2,8,6), (x-2,8,11), (x-2,24,11),
   (x-2,24,4), (x-2,25,4), (x,25,4), (x+2,25,4),
   (x+2,25,-1), (x,25,-1), (x,18,-1)]

def headBayCorners (x startZ bayZ : Int) : List Pt :=
  [(x,18,startZ-2), (x-2,18,startZ-2),
   (x-2,24,startZ-2), (x-2,24,bayZ+4),
   (x-2,25,bayZ+4), (x,25,bayZ+4),
   (x+2,25,bayZ+4), (x+2,25,bayZ-1),
   (x,25,bayZ-1), (x,18,bayZ-1)]

def headPoints (x : Int) : List Pt :=
  polyline (headFirstCorners x ++ headBayCorners x (-1) (-21) ++
    headBayCorners x (-22) (-42))

def forkBay (x : Int) (q : Pt) : Option Bay :=
  if q = (x,18,-1) then some 0
  else if q = (x,18,-22) then some 1
  else if q = (x,18,-43) then some 2
  else none

def headTile (p : Parity) (x : Int) (i : Fin (headPoints x).length) :
    PhysicalTile 3 Label :=
  let base := serialTile (headPoints x) (x,8,5)
    (.route p .upperStart) (fun k => .route p (.headEdge k)) none i
  let bay := forkBay x (point (headPoints x) i)
  fun e =>
    if e = zp then
      match bay with
      | some k => some (.gateWire p k)
      | none => base e
    else base e

def headPiece (p : Parity) (x : Int) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange (headPoints x).length).flatMap fun i =>
    let q := point (headPoints x) i
    let head := (pos q.1 q.2.1 q.2.2, headTile p x i)
    match forkBay x q with
    | some k => [head, (pos q.1 q.2.1 (q.2.2 + 1), gateTile p k)]
    | none => [head]

def routeColumn (j : Nat) : Int := 32 * (j : Int) - 1

def segmentPiece (p : Parity) (first : Bool) (j : Nat) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let x := routeColumn j
  lowerPiece p first x ++ westRoutePiece p x ++
    [(pos (x-32) 8 5, middleForkTile p)]

def routePiece (p : Parity) (length : Nat) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let xLast : Int := 32 * ((length - 1 : Nat) : Int) + 31
  tailPiece p xLast ++ [(pos xLast 8 5, tailForkTile p)] ++
    ((List.range length).reverse.flatMap fun i =>
      let j := i + 1
      segmentPiece p (decide (j = length)) j) ++
    headPiece p (-1)

end Tile.Construction.Passes.Fan.Route

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralInventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.Route

def NoLaunch (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity), t e ≠ some (.bfLaunch q)

def NoLaunchZm (t : PhysicalTile 3 Label) : Prop :=
  ∀ (q : Parity), t zm ≠ some (.bfLaunch q)

end Tile.Construction.Passes.Fan.StructuralLaunchFibre

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

def selectedPort (outPort : Option (Direction 3 × Label))
    (e : Direction 3) : Option Label :=
  match outPort with
  | some (d, g) => if e = d then some g else none
  | none => none

end Tile.Construction.Passes.Fan.StructuralLaunchRoute

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

inductive Role where
  | tail (i : Fin (tailPoints 31).length)
  | tailFork
  | lowerFirst (i : Fin (lowerPoints true 31).length)
  | lowerMiddle (i : Fin (lowerPoints false 31).length)
  | west (i : Fin 30)
  | middleFork
  | head (i : Fin (headPoints (-1)).length)
  | gate (bay : Bay)
  deriving Fintype

def roleTile (p : Parity) : Role → PhysicalTile 3 Label
  | .tail i => serialTile (tailPoints 31) (31, 1, 0)
      (.resetStart p .live) (fun k => .route p (.tailEdge k))
      (some (xm, .route p .tailFork)) i
  | .tailFork => tailForkTile p
  | .lowerFirst i => serialTile (lowerPoints true 31) (31, 8, 5)
      (.route p (.lowerStart true)) (fun k => .route p (.lowerEdge true k))
      (some (xm, .west p .entrance)) i
  | .lowerMiddle i => serialTile (lowerPoints false 31) (31, 8, 5)
      (.route p (.lowerStart false)) (fun k => .route p (.lowerEdge false k))
      (some (xm, .west p .entrance)) i
  | .west i => westTile p i
  | .middleFork => middleForkTile p
  | .head i => headTile p (-1) i
  | .gate bay => gateTile p bay

def routeRoleFamily : Tile.Construction.Family.Family Label where
  Index := Parity × Role
  gen := fun x => roleTile x.1 x.2

end Tile.Construction.Passes.Fan.StructuralRouteRoles

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

/-- Translate only the x coordinate of a source point. -/
def shiftX (d : Int) (p : Pt) : Pt := (p.1 + d, p.2)

end Tile.Construction.Passes.Fan.StructuralTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralTranslate

end Tile.Construction.Passes.Fan.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Lift.Lft1Guide
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

def incoming (i : Fin 63) : GuidePort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 63) : GuidePort :=
  if h : i.val + 1 < 63 then .edge ⟨i.val, by omega⟩ else .fork

def guideTile (p : Parity) (next : State) (i : Fin 63) :
    PhysicalTile 3 String := fun e =>
  if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint i) then
    some (guidePortSpell p next (incoming i))
  else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i) then
    some (guidePortSpell p next (outgoing i))
  else none

def guidePiece (p : Parity) (next : State) :
    List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTile p next i)

end Tile.Construction.Passes.Lift.Lft1Guide



end

-- source: Tile.Construction.Passes.Delay.Guide
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Guide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

def incoming (i : Fin 63) : GuidePort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 63) : GuidePort :=
  if h : i.val + 1 < 63 then .edge ⟨i.val, by omega⟩ else .fork

def guideTile (μ : Mode) (p : Parity) (next : DState) (i : Fin 63) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label := fun e =>
  if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint i) then
    some (.guide μ p next (incoming i))
  else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
          (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i) then
    some (.guide μ p next (outgoing i))
  else none

def guidePiece (μ : Mode) (p : Parity) (next : DState) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTile μ p next i)

end Tile.Construction.Passes.Delay.Guide



end

-- source: Tile.Construction.Passes.Delay.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.Control

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

/-- At an output phase `ph`, source `r(ph)` is `(17*ph) mod 32`; the
rotated-row offset is `C-r`. Actual route keys come from `keyOf DState`,
which selects only scheduled output phases. -/
def depositOffset (phase : Nat) : Int :=
  17 - (((17 * phase) % 32 : Nat) : Int)

def tailPoints (x y : Int) (fromZ1 : Bool) : List Pt :=
  Tile.Construction.Passes.Fan.StructuralGuide.polyline
    [(x, y+2, if fromZ1 then 1 else 0), (x,y+2,5),
     (x+1,y+2,5), (x+1,y+8,5)]

def cleanAfter : Pt → List Pt → List Pt
  | _, [] => []
  | previous, q :: rest =>
      if q = previous then cleanAfter previous rest
      else q :: cleanAfter q rest

def cleanCorners : List Pt → List Pt
  | [] => []
  | q :: rest => q :: cleanAfter q rest

def excursionCorners (x y v : Int) (bit first final : Bool) : List Pt := Id.run do
  let X := x + 12
  let OY := y + v
  let Yb := OY - 2
  let bx := X + 2 * (if bit then 0 else 1)
  let xv1 := x + 3
  let xv2 := x + 5
  let mut points : List Pt :=
    [(x,y+2,0), (xv1,y+2,0), (xv1,y+2,-2)]
  if first then
    let Ky := OY - 31
    points := points ++
      [(xv1,Ky-1,-2), (X+1,Ky-1,-2), (X+1,Ky-1,1),
       (X+1,Ky,1), (X+1,Ky,2), (X-2,Ky,2), (X-2,Ky,-2),
       (X-4,Ky,-2), (X-4,Yb,-2)]
  else
    points := points ++ [(xv1,Yb,-2)]
  points := points ++ [(bx,Yb,-2), (bx,Yb,3)]
  if final then
    points := points ++
      [(X,OY+4,3), (X+8,OY+4,3), (X+8,OY+4,4),
       (X+8,OY+1,4), (X+7,OY+1,4), (X+7,OY+1,-1),
       (X+1,OY+1,-1), (X+1,OY+1,0)]
  else
    points := points ++
      [(bx,Yb+3,3), (X+2,Yb+3,3), (X+2,Yb+3,-3),
       (X-2,Yb+3,-3), (X-2,Yb+3,2), (xv2,Yb+3,2),
       (xv2,y+2,2), (xv2,y+2,1), (x,y+2,1)]
  return points

def excursionPoints (x y : Int) (phase : Nat) (bit first final : Bool) :
    List Pt :=
  Tile.Construction.Passes.Fan.StructuralGuide.polyline <|
    cleanCorners (excursionCorners x y (depositOffset phase) bit first final)

/-- The source serial prefix before the reset fork. A final key stops at
the rotated gate; a non-final deposit continues into the common reset tail. -/
def prefixPoints (x y : Int) : DKey → List Pt
  | .idle _ => tailPoints x y false
  | .deposit phase bit first final =>
      let ex := excursionPoints x y phase bit first final
      if final then ex else ex ++ (tailPoints x y true).drop 1
  | .dormant => []

/-- Source `lower_reset_path` corners before axis interpolation.  The first
segment has the cap at `(x, y+18, 1)`; later segments use `(x, y+19, 0)`.
Both end immediately east of the westbound chain. -/
def lowerCorners (x y : Int) (first : Bool) : List Pt :=
  let markerY := y + (if first then 18 else 19)
  let markerZ : Int := if first then 1 else 0
  let initial : List Pt :=
    [(x,y+8,4), (x,y+9,4), (x-1,y+9,4),
     (x-1,y+9,9), (x-1,markerY,9),
     (x-1,markerY,markerZ), (x,markerY,markerZ)]
  let suffix : List Pt :=
    if first then
      [(x+1,markerY,markerZ), (x+1,markerY,-1),
       (x-1,markerY,-1), (x-1,y+8,-1), (x-1,y+8,5)]
    else
      [(x,markerY,-1), (x-1,markerY,-1),
       (x-1,y+8,-1), (x-1,y+8,5)]
  initial ++ suffix

def lowerPoints (x y : Int) (first : Bool) : List Pt :=
  Tile.Construction.Passes.Fan.StructuralGuide.polyline (lowerCorners x y first)

/-- Source `head_path` is the same finite path at every route length. -/
def headCorners (x y : Int) : List Pt :=
  [(x,y+8,6), (x-2,y+8,6), (x-2,y+8,11),
   (x-2,y+24,11), (x-2,y+24,4), (x-2,y+25,4),
   (x,y+25,4), (x+2,y+25,4), (x+2,y+25,-1),
   (x,y+25,-1), (x,y+18,-1), (x,y+18,0)]

def headPoints (x y : Int) : List Pt :=
  Tile.Construction.Passes.Fan.StructuralGuide.polyline (headCorners x y)

end Tile.Construction.Passes.Delay.StructuralRouteGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

def point (xs : List Pt) (i : Fin xs.length) : Pt := xs[i.val]'i.isLt

def prior (xs : List Pt) (producer : Pt) (i : Fin xs.length) : Pt :=
  if i.val = 0 then producer else point xs ⟨i.val - 1, by omega⟩

def serialTile (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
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

def prefixEdge (μ : Mode) (p : Parity) (k : DKey) (i : Nat) :
    Tile.Construction.Passes.Delay.Core.Label :=
  match k with
  | .idle _ => .route μ p k (.tailEdge i)
  | .deposit .. => .route μ p k (.excursionEdge i)
  | .dormant => .route μ p k (.tailEdge i)

def prefixFinal (μ : Mode) (p : Parity) (k : DKey) :
    Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label) :=
  match k with
  | .deposit phase _ _ true => some (zp, .gate μ (uniformLaunch p phase))
  | .dormant => none
  | _ => some (xm, .route μ p k .tailFork)

def prefixTile (μ : Mode) (p : Parity) (k : DKey) (x y : Int)
    (i : Fin (prefixPoints x y k).length) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  serialTile (prefixPoints x y k) (x,y+1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k) i

def prefixPiece (μ : Mode) (p : Parity) (k : DKey) (x y : Int) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  (List.finRange (prefixPoints x y k).length).map fun i =>
    let q := point (prefixPoints x y k) i
    (pos q.1 q.2.1 q.2.2, prefixTile μ p k x y i)

end Tile.Construction.Passes.Delay.StructuralRoutePrefix

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

def lowerTile (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x y : Int)
    (i : Fin (lowerPoints x y first).length) : PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label :=
  serialTile (lowerPoints x y first) (x,y+8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩)) i

def lowerPiece (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x y : Int) : List (Position 3 × PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label) :=
  (List.finRange (lowerPoints x y first).length).map fun i =>
    let q := point (lowerPoints x y first) i
    (pos q.1 q.2.1 q.2.2, lowerTile μ p k first x y i)

def westTile (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin 30) : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  fun e => (Tile.Construction.Passes.Delay.West.westTile μ p k i e).map
      Tile.Construction.Passes.Delay.Core.Label.west

def westPiece (μ : Mode) (p : Parity) (k : DKey)
    (x y : Int) : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  (List.finRange 30).map fun i =>
    (pos (x-2-(i.val : Int)) (y+8) 5, westTile μ p k i)

def middleForkTile (μ : Mode) (p : Parity) (k : DKey) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label := fun e =>
  if e = xp then some (.west ⟨μ,p,k,.arrive⟩)
  else if e = zm then some (.route μ p k (.lowerStart false))
  else if e = zp then some (.route μ p k .upperStart)
  else none

def tailForkTile (μ : Mode) (p : Parity) (k : DKey) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label := fun e =>
  if e = xp then some (.route μ p k .tailFork)
  else if e = zm then some (.route μ p k (.lowerStart true))
  else if e = zp then some (.route μ p k .upperStart)
  else none

def headTile (μ : Mode) (p : Parity) (k : DKey)
    (nextLaunch : Tile.Construction.Passes.Delay.Core.Label) (x y : Int)
    (i : Fin (headPoints x y).length) : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  serialTile (headPoints x y) (x,y+8,5)
    (.route μ p k .upperStart)
    (fun n => .route μ p k (.headEdge n))
    (some (zp, nextLaunch)) i

def headPiece (μ : Mode) (p : Parity) (k : DKey)
    (nextLaunch : Tile.Construction.Passes.Delay.Core.Label) (x y : Int) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  (List.finRange (headPoints x y).length).map fun i =>
    let q := point (headPoints x y) i
    (pos q.1 q.2.1 q.2.2, headTile μ p k nextLaunch x y i)

def segmentPiece (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x y : Int) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  lowerPiece μ p k first x y ++ westPiece μ p k x y ++
    [(pos (x-32) (y+8) 5, middleForkTile μ p k)]

/-- Source `next_start` advances the 32-phase clock once.  This uses the
existing semantic driver `startOf`, not a route-row index.  Dormant keys do
not enter a continuing route. -/
def phaseOf : DKey → Nat
  | .idle phase => phase
  | .deposit phase _ _ _ => phase
  | .dormant => 0

def nextState (k : DKey) : DState :=
  startOf ((phaseOf k + 1) % 32) false

def nextLaunch (μ : Mode) (p : Parity) (k : DKey) :
    Tile.Construction.Passes.Delay.Core.Label :=
  .north μ (.lo p.flip (nextState k) 3)

/-- `n` is the actual pass word length.  It determines how many translated
segments are placed, while the physical label grammar stays finite. -/
def continuingPiece (μ : Mode) (p : Parity) (k : DKey)
    (ox y : Int) (n : Nat) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let xLast := ox - 1 + 32 * (n : Int)
  prefixPiece μ p k xLast y ++
    [(pos xLast (y+8) 5, tailForkTile μ p k)] ++
    ((List.range n).reverse.flatMap fun i =>
      let j := i + 1
      segmentPiece μ p k (decide (j = n)) (ox - 1 + 32 * (j : Int)) y) ++
    headPiece μ p k (nextLaunch μ p k) (ox-1) y

end Tile.Construction.Passes.Delay.StructuralRouteContinuation

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

inductive Role (k : DKey) where
  | prefix (i : Fin (prefixPoints 31 0 k).length)
  | tailFork (h : continuing k = true)
  | lowerFirst (h : continuing k = true)
      (i : Fin (lowerPoints 31 0 true).length)
  | lowerMiddle (h : continuing k = true)
      (i : Fin (lowerPoints 31 0 false).length)
  | west (h : continuing k = true) (i : Fin 30)
  | middleFork (h : continuing k = true)
  | head (h : continuing k = true)
      (i : Fin (headPoints (-1) 0).length)
  deriving Fintype

def roleTile (μ : Mode) (p : Parity) (k : DKey) :
    Role k → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label
  | .prefix i => prefixTile μ p k 31 0 i
  | .tailFork _ => tailForkTile μ p k
  | .lowerFirst _ i => lowerTile μ p k true 31 0 i
  | .lowerMiddle _ i => lowerTile μ p k false 31 0 i
  | .west _ i => westTile μ p k i
  | .middleFork _ => middleForkTile μ p k
  | .head _ i => headTile μ p k (nextLaunch μ p k) (-1) 0 i

abbrev LiveState := {s : DState // (keyOf s).live = true}

abbrev Params := Mode × Parity × LiveState

abbrev RouteIndex := Sigma fun params : Params => Role (keyOf params.2.2.val)

opaque routeIndexFintype : Fintype RouteIndex := inferInstance

def routeFamily : Tile.Construction.Family.Family Tile.Construction.Passes.Delay.Core.Label where
  Index := RouteIndex
  fintype := routeIndexFintype
  gen := fun i => roleTile i.1.1 i.1.2.1 (keyOf i.1.2.2.val) i.2

end Tile.Construction.Passes.Delay.StructuralRouteRoles



end

-- source: Tile.Construction.Passes.Tdm.ForkFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ForkFamily

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.North

abbrev Params := Pass × Mode × Parity

/-- The final guide point is `(31,1,0)` and its predecessor is `(30,1,0)`,
so the fork receives the guide on its `xm` face. -/
def incomingDir : Direction 3 :=
  Tile.Construction.Passes.Fan.StructuralGuide.toward
    (Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint ⟨64, by decide⟩)
    (Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint ⟨63, by decide⟩)

def guideForkSpelling (j : Pass) (mu : Mode) (p : Parity) : String :=
  modeSpell mu (guidePortSpell j p .fork)

/-- The source's `launch_label(TDM,p,"TDM.j")`, after `mode_tile`.  The LU
receiver is the first native tile, whose `zm` face is the state's `lo[3]`.
-/
def stationLaunchSpelling (j : Pass) (mu : Mode) (p : Parity) : String :=
  lo j mu p 3

def resetStartForkSpelling (j : Pass) (mu : Mode) (p : Parity) : String :=
  modeSpell mu
    ("c43-r1-reset-start[" ++ parityName p ++ ",TDM" ++
      toString (j.val + 1) ++ "]")

/-- Exact six-face tile produced by `native_and_guide`, then `mode_tile`. -/
def forkTile (j : Pass) (mu : Mode) (p : Parity) : PhysicalTile 3 String :=
  tile3 incomingDir (guideForkSpelling j mu p)
    zp (stationLaunchSpelling j mu p)
    yp (resetStartForkSpelling j mu p)

def forkFamily : Tile.Construction.Family.Family String where
  Index := Params
  fintype := inferInstance
  gen q := forkTile q.1 q.2.1 q.2.2

end Tile.Construction.Passes.Tdm.ForkFamily



end

-- source: Tile.Construction.Passes.Delay.Return
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Return

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

def evenReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  let rise := if w then [(3,y,0), (3,17,0), (3,18,0)] else [(3,y,0)]
  rise ++ [(3,18,1), (3,18,2), (3,18,3)] ++
    (List.range 17).map (fun k => (3, 17 - (k : Int), 3)) ++
    [(3,1,2), (3,1,1), (3,1,0), (4,1,0)]

def oddReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  [(3,y,0), (4,y,0), (4,y,1), (4,y,2), (4,y,3)] ++
    (List.range (19 - y).toNat).map (fun k => (4, y + 1 + (k : Int), 3)) ++
    [(5,19,3)] ++
    (List.range 18).map (fun k => (5, 18 - (k : Int), 3)) ++
    [(5,1,2), (5,1,1), (5,1,0), (6,1,0)]

def returnPoints (p : Parity) (w : Bool) : List Pt :=
  if p == .odd then oddReturnPoints w else evenReturnPoints w

def returnPoint (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  (returnPoints p w)[i.val]'i.isLt

def predecessor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if i.val = 0 then (2, sourceStoreY w, 0)
  else returnPoint p w ⟨i.val - 1, by omega⟩

def successor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if h : i.val + 1 < (returnPoints p w).length then
    returnPoint p w ⟨i.val + 1, h⟩
  else if p == .odd then (7,1,0) else (5,1,0)

def returnTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let w := (delta s b).1
  let tr := transitionOf p s b
  let q := (delta s b).2
  fun e =>
    if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p w i) (predecessor p w i) then
      some (.north μ (.returnPath tr i.val))
    else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p w i) (successor p w i) then
      some (if i.val + 1 < (returnPoints p w).length then
        .north μ (.returnPath tr (i.val + 1))
      else .north μ (.lo p q 0))
    else none

def evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let q := (delta s b).2
  [(pos 5 1 0, tile2 xm (.north μ (.lo p q 0)) xp (.north μ (.lo p q 1))),
   (pos 6 1 0, tile2 xm (.north μ (.lo p q 1)) xp (.north μ (.lo p q 2))),
   (pos 7 1 0, tile2 xm (.north μ (.lo p q 2)) zp (.north μ (.lo p q 3)))]

def oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let q := (delta s b).2
  [(pos 7 1 0, tile2 xm (.north μ (.lo p q 0)) zp (.north μ (.lo p q 3)))]

end Tile.Construction.Passes.Delay.Return



end

-- source: Tile.Construction.Passes.Tdn.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdn.Core

abbrev GuidePort := Tile.Construction.Passes.Tdm.Core.GuidePort

abbrev Params := Pass × Parity

def guideRelabel (q : Params) : GuidePort → String
  | .entrance => guideIn q.1 q.2
  | .edge k => guideEdge q.1 q.2 k
  | .fork => guideFork q.1 q.2

/-- The generic source guide geometry, instantiated for all TDN passes. -/
def guideFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Passes.Tdm.GuideFamily.baseFamily.product Params
    (fun q t => GlueLift.liftTile (guideRelabel q) t)

/-- The source fork receives the guide on `xm`, launches the same station on
`zp`, and exposes the keyed reset-start connector on `yp`. -/
def forkTile (j : Pass) (p : Parity) : PhysicalTile 3 String :=
  Tile.Construction.Passes.Tdm.North.tile3
    xm (guideFork j p) zp (lo j p 3) yp (resetStart j p)

def forkFamily : Tile.Construction.Family.Family String where
  Index := Params
  fintype := inferInstance
  gen q := forkTile q.1 q.2

end Tile.Construction.Passes.Tdn.GuideFork



end

-- source: Tile.Construction.Passes.Tdm.RouteFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

abbrev Params := Pass × Mode × Parity

def point (xs : List Pt) (i : Fin xs.length) : Pt := xs[i.val]'i.isLt

def prior (xs : List Pt) (producer : Pt) (i : Fin xs.length) : Pt :=
  if i.val = 0 then producer else point xs ⟨i.val - 1, by omega⟩

/-- Generic two-face source serial tile, specialized below to exact TDM
String labels. -/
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
      | some (d,g) => if e = d then some g else none
      | none => none

def routeKey (j : Pass) : String := "TDM" ++ toString (j.val + 1)

def keyed (j : Pass) (mu : Mode) (base : String) : String :=
  modeSpell mu (base ++ "#" ++ routeKey j)

def routeLabel (j : Pass) (mu : Mode) (family : String)
    (fields : List String) : String :=
  keyed j mu ("c43-r1-" ++ family ++ "[" ++ String.intercalate "," fields ++ "]")

def resetStart (j : Pass) (mu : Mode) (p : Parity) : String :=
  modeSpell mu ("c43-r1-reset-start[" ++ parityName p ++ "," ++
    routeKey j ++ "]")

def tailEdge (j : Pass) (mu : Mode) (p : Parity) (i : Nat) : String :=
  routeLabel j mu "edge" ["tail",parityName p,toString i]

def tailFork (j : Pass) (mu : Mode) (p : Parity) : String :=
  routeLabel j mu "reset-tail-fork" [parityName p]

def lowerStart (j : Pass) (mu : Mode) (p : Parity) (first : Bool) : String :=
  routeLabel j mu "reset-lower"
    [parityName p, if first then "first" else "middle"]

def lowerEdge (j : Pass) (mu : Mode) (p : Parity)
    (first : Bool) (i : Nat) : String :=
  routeLabel j mu "edge"
    ["lower",parityName p,if first then "first" else "middle",toString i]

def westIn (j : Pass) (mu : Mode) (p : Parity) : String :=
  routeLabel j mu "reset-west-in" [parityName p]

def westEdge (j : Pass) (mu : Mode) (p : Parity) (i : Nat) : String :=
  routeLabel j mu "edge" ["west",parityName p,toString i]

def westArrive (j : Pass) (mu : Mode) (p : Parity) : String :=
  routeLabel j mu "reset-arrive" [parityName p]

def upperStart (j : Pass) (mu : Mode) (p : Parity) : String :=
  routeLabel j mu "reset-upper" [parityName p]

def headEdge (j : Pass) (mu : Mode) (p : Parity) (i : Nat) : String :=
  routeLabel j mu "edge" ["head",parityName p,toString i]

def delayParity (p : Parity) : Tile.Construction.Passes.Delay.Control.Parity :=
  if p then .odd else .even

def delayMode (mu : Mode) : Tile.Construction.Passes.Delay.Control.Mode :=
  if mu then .T else .D

/-- Exact receiver launch exposed after mode suffixing the route. -/
def nextLaunch (j : Pass) (mu : Mode) (p : Parity) : String :=
  if h : j.val < 2 then
    Tile.Construction.Passes.Tdm.North.lo ⟨j.val + 1, by omega⟩ mu (!p) 3
  else
    Tile.Construction.Passes.Delay.NorthSpelling.spell (delayMode mu)
      (.lo (delayParity (!p))
        Tile.Construction.Passes.Delay.Control.initial 3)

def tailTile (j : Pass) (mu : Mode) (p : Parity)
    (i : Fin (tailPoints 31 0 false).length) : PhysicalTile 3 String :=
  serialTile (tailPoints 31 0 false) (31,1,0) (resetStart j mu p)
    (tailEdge j mu p) (some (xm,tailFork j mu p)) i

def tailForkTile (j : Pass) (mu : Mode) (p : Parity) : PhysicalTile 3 String :=
  fun e =>
    if e = xp then some (tailFork j mu p)
    else if e = zm then some (lowerStart j mu p true)
    else if e = zp then some (upperStart j mu p)
    else none

def lowerTile (j : Pass) (mu : Mode) (p : Parity) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) : PhysicalTile 3 String :=
  serialTile (lowerPoints 31 0 first) (31,8,5)
    (lowerStart j mu p first) (lowerEdge j mu p first)
    (some (xm,westIn j mu p)) i

def westTile (j : Pass) (mu : Mode) (p : Parity)
    (i : Fin 30) : PhysicalTile 3 String := fun e =>
  let incoming := if i.val = 0 then westIn j mu p else westEdge j mu p (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then westEdge j mu p i.val
    else westArrive j mu p
  if e = xp then some incoming else if e = xm then some outgoing else none

def middleForkTile (j : Pass) (mu : Mode) (p : Parity) : PhysicalTile 3 String :=
  fun e =>
    if e = xp then some (westArrive j mu p)
    else if e = zm then some (lowerStart j mu p false)
    else if e = zp then some (upperStart j mu p)
    else none

def headTile (j : Pass) (mu : Mode) (p : Parity)
    (i : Fin (headPoints (-1) 0).length) : PhysicalTile 3 String :=
  serialTile (headPoints (-1) 0) (-1,8,5) (upperStart j mu p)
    (headEdge j mu p) (some (zp,nextLaunch j mu p)) i

/-- Exactly the physical role types that can occur in any source route of
length one through five. -/
inductive Role where
  | tail (i : Fin (tailPoints 31 0 false).length)
  | tailFork
  | lowerFirst (i : Fin (lowerPoints 31 0 true).length)
  | lowerMiddle (i : Fin (lowerPoints 31 0 false).length)
  | west (i : Fin 30)
  | middleFork
  | head (i : Fin (headPoints (-1) 0).length)
  deriving Fintype

def roleTile (j : Pass) (mu : Mode) (p : Parity) : Role → PhysicalTile 3 String
  | .tail i => tailTile j mu p i
  | .tailFork => tailForkTile j mu p
  | .lowerFirst i => lowerTile j mu p true i
  | .lowerMiddle i => lowerTile j mu p false i
  | .west i => westTile j mu p i
  | .middleFork => middleForkTile j mu p
  | .head i => headTile j mu p i

end Tile.Construction.Passes.Tdm.RouteFamily



end

-- source: Tile.Construction.Passes.Delay.DepositRepairGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners cleanCorners)

/-- A deposit parameter carries the actual valid source control, rather
than an arbitrary tuple of unbounded natural-number fields. -/
abbrev DepositState := {s : DState // ∃ ph bit first final,
  keyOf s = .deposit ph bit first final}

noncomputable instance depositStateFintype : Fintype DepositState := Fintype.ofFinite _

/-- The accepted translation is applied to the complete source excursion. -/
def translate (q : Pt) : Pt := (q.1 + 1, q.2.1 + 3, q.2.2)

/-- Replace the single source wall by its specified two-level detour. The
cut index is determined by source constructors, never by searching points. -/
def repairedExcursionCorners (v : Int) (bit first final : Bool) : List Pt :=
  let old := (excursionCorners 31 0 v bit first final).map translate
  let cut := (if first then 14 else 6) + (if final then 5 else 2)
  let Y := v + 4
  let detour : List Pt := if final then
    [(51,Y,3), (51,Y+1,3), (51,Y+1,1), (51,Y,1)]
    else [(46,Y+1,3), (46,Y+1,1), (46,Y,1)]
  old.take cut ++ detour ++ old.drop cut

/-- Entry and continuing reset rejoin, in the unchanged global frame. The
last three corners are the original tail after its shared initial corner. -/
def corners (v : Int) (bit first final : Bool) : List Pt :=
  [(31,2,0), (32,2,0)] ++ repairedExcursionCorners v bit first final ++
    (if final then [] else
      [(31,5,1), (31,2,1), (31,2,5), (32,2,5), (32,8,5)])

/-- Axis interpolation removes shared segment endpoints exactly once. -/
def points (ph : Nat) (bit first final : Bool) : List Pt :=
  polyline (cleanCorners (corners (depositOffset ph) bit first final))

/-- The separately scheduled source fork precedes the replacement. -/
def producer : Pt := (31,1,0)

end Tile.Construction.Passes.Delay.DepositRepairGeometry



end

-- source: Tile.Construction.Passes.Lift.Lft1Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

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

set_option backward.isDefEq.respectTransparency false in
/-- The two productive LIFT_1 final keys from the unmutated controller. -/
inductive RouteKey where
  | D | T
  deriving DecidableEq, Fintype, Repr

def routeKeyName : RouteKey → String
  | .D => "LFT1D"
  | .T => "LFT1T"

def keyed (k : RouteKey) (base : String) : String := base ++ "#" ++ routeKeyName k

def routeLabel (k : RouteKey) (family : String) (fields : List String) : String :=
  keyed k ("c43-r1-" ++ family ++ "[" ++ String.intercalate "," fields ++ "]")

def resetStart (p : Parity) (k : RouteKey) : String :=
  "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ routeKeyName k ++ "]"

def tailEdge (p : Parity) (k : RouteKey) (i : Nat) : String :=
  routeLabel k "edge" ["tail", paritySpell p, toString i]

def tailFork (p : Parity) (k : RouteKey) : String :=
  routeLabel k "reset-tail-fork" [paritySpell p]

def lowerStart (p : Parity) (k : RouteKey) (first : Bool) : String :=
  routeLabel k "reset-lower"
    [paritySpell p, if first then "first" else "middle"]

def lowerEdge (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) : String :=
  routeLabel k "edge"
    ["lower", paritySpell p, if first then "first" else "middle", toString i]

def westIn (p : Parity) (k : RouteKey) : String :=
  routeLabel k "reset-west-in" [paritySpell p]

def westEdge (p : Parity) (k : RouteKey) (i : Nat) : String :=
  routeLabel k "edge" ["west", paritySpell p, toString i]

def westArrive (p : Parity) (k : RouteKey) : String :=
  routeLabel k "reset-arrive" [paritySpell p]

def upperStart (p : Parity) (k : RouteKey) : String :=
  routeLabel k "reset-upper" [paritySpell p]

def headEdge (p : Parity) (k : RouteKey) (i : Nat) : String :=
  routeLabel k "edge" ["head", paritySpell p, toString i]

/-- `lift.py:launch_for` for the next LFT.2 receiver. LIFT_1 itself is
mode-free; the mode suffix occurs only on the receiver-owned launch. -/
def nextLaunch (p : Parity) (k : RouteKey) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p.flip ++ "," ++
    paritySpell p.flip ++ ":kLFT.2,3]]]~" ++
    (match k with | .D => "D" | .T => "T")

def tailPiece (p : Parity) (k : RouteKey) (x : Int) :
    List (Position 3 × PhysicalTile 3 String) :=
  serialPiece (tailPoints x 0 false) (x, 1, 0) (resetStart p k)
    (tailEdge p k) (some (xm, tailFork p k))

def tailForkTile (p : Parity) (k : RouteKey) : PhysicalTile 3 String := fun e =>
  if e = xp then some (tailFork p k)
  else if e = zm then some (lowerStart p k true)
  else if e = zp then some (upperStart p k)
  else none

def lowerPiece (p : Parity) (k : RouteKey) (first : Bool) (x : Int) :
    List (Position 3 × PhysicalTile 3 String) :=
  serialPiece (lowerPoints x 0 first) (x, 8, 5) (lowerStart p k first)
    (lowerEdge p k first) (some (xm, westIn p k))

def westTile (p : Parity) (k : RouteKey) (i : Fin 30) : PhysicalTile 3 String := fun e =>
  let incoming := if i.val = 0 then westIn p k else westEdge p k (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then westEdge p k i.val else westArrive p k
  if e = xp then some incoming else if e = xm then some outgoing else none

def westPiece (p : Parity) (k : RouteKey) (x : Int) :
    List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange 30).map fun i =>
    (pos (x - 2 - (i.val : Int)) 8 5, westTile p k i)

def middleForkTile (p : Parity) (k : RouteKey) : PhysicalTile 3 String := fun e =>
  if e = xp then some (westArrive p k)
  else if e = zm then some (lowerStart p k false)
  else if e = zp then some (upperStart p k)
  else none

def headPiece (p : Parity) (k : RouteKey) :
    List (Position 3 × PhysicalTile 3 String) :=
  serialPiece (headPoints (-1) 0) (-1, 8, 5) (upperStart p k)
    (headEdge p k) (some (zp, nextLaunch p k))

def segmentPiece (p : Parity) (k : RouteKey) (first : Bool) (j : Nat) :
    List (Position 3 × PhysicalTile 3 String) :=
  let x : Int := 32 * (j : Int) - 1
  lowerPiece p k first x ++ westPiece p k x ++
    [(pos (x - 32) 8 5, middleForkTile p k)]

/-- Route for an arbitrary positive number of source stations. The frozen
stock needs only lengths one through five because longer routes repeat the
same physical role types at translated x positions. -/
def routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    List (Position 3 × PhysicalTile 3 String) :=
  let xLast : Int := 32 * (n : Int) - 1
  tailPiece p k xLast ++ [(pos xLast 8 5, tailForkTile p k)] ++
    ((List.range n).reverse.flatMap fun i =>
      let j := i + 1
      segmentPiece p k (decide (j = n)) j) ++
    headPiece p k

def routePiece (p : Parity) (k : RouteKey) (n0 : Fin 5) :
    List (Position 3 × PhysicalTile 3 String) :=
  routePieceN p k (n0.val + 1)

end Tile.Construction.Passes.Lift.Lft1Route



end

-- source: Tile.Construction.Passes.Lift.Lft1Return
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Return

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Store

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

def returnPoints (p : Parity) (w : Bool) : List Pt :=
  Tile.Construction.Passes.Delay.Return.returnPoints p w

def returnPoint (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  (returnPoints p w)[i.val]'i.isLt

def predecessor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if i.val = 0 then (2, sourceStoreY w, 0)
  else returnPoint p w ⟨i.val - 1, by omega⟩

def successor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if h : i.val + 1 < (returnPoints p w).length then
    returnPoint p w ⟨i.val + 1, h⟩
  else if p = .odd then (7,1,0) else (5,1,0)

def returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : PhysicalTile 3 String :=
  let w := written s b
  let tr := transitionOf p s b
  let q := step s b
  fun e =>
    if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p w i) (predecessor p w i) then
      some (northPortSpell (.returnPath tr i.val))
    else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p w i) (successor p w i) then
      some (if i.val + 1 < (returnPoints p w).length then
        northPortSpell (.returnPath tr (i.val + 1))
      else northPortSpell (.lo p q 0))
    else none

def evenLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let q := step s b
  [(pos 5 1 0, tile2 xm (northPortSpell (.lo p q 0))
      xp (northPortSpell (.lo p q 1))),
   (pos 6 1 0, tile2 xm (northPortSpell (.lo p q 1))
      xp (northPortSpell (.lo p q 2))),
   (pos 7 1 0, tile2 xm (northPortSpell (.lo p q 2))
      zp (northPortSpell (.lo p q 3)))]

def oddLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let q := step s b
  [(pos 7 1 0, tile2 xm (northPortSpell (.lo p q 0))
      zp (northPortSpell (.lo p q 3)))]

end Tile.Construction.Passes.Lift.Lft1Return



end

-- source: Tile.Construction.Passes.Delay.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Guide

def northShift (y : Int) (q : Position 3) : Position 3 :=
  pos (q 0) (q 1 + if y ≤ q 1 then 1 else 0) (q 2)

def storeBridge (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  (pos (storeX p) y 2,
   tile2 ym (.north μ (.bridge tr 0 false)) yp (.north μ (.bridge tr 0 true)))

def changedStoreTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  fun e =>
    if q = pos (storeX p) (y - 1) 2 ∧ e = yp then
      some (.north μ (.bridge tr 0 false))
    else if q = pos (storeX p) y 2 ∧ e = ym then
      some (.north μ (.bridge tr 0 true))
    else t e

def nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let y := sourceStoreY (delta s b).1
  (rawStorePiece μ p s b).flatMap fun (q, t) =>
    let translated := (northShift y q, changedStoreTile μ p s b q t)
    if q = pos (storeX p) y 2 then [storeBridge μ p s b, translated]
    else [translated]

def returnBridge (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  let x : Int := if p == .odd then 5 else 3
  (pos x y 3,
   tile2 yp (.north μ (.bridge tr 1 false)) ym (.north μ (.bridge tr 1 true)))

def crossesDown (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let next := successor p w i
  decide (here.2.1 = sourceStoreY w ∧ next.2.1 = sourceStoreY w - 1)

def crossesIn (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let prev := predecessor p w i
  decide (here.2.1 = sourceStoreY w - 1 ∧ prev.2.1 = sourceStoreY w)

def changedReturnTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let w := (delta s b).1
  let tr := transitionOf p s b
  let original := returnTile μ p s b i
  fun e =>
    if crossesDown p w i ∧ e = ym then
      some (.north μ (.bridge tr 1 false))
    else if crossesIn p w i ∧ e = yp then
      some (.north μ (.bridge tr 1 true))
    else original e

def nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let w := (delta s b).1
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated :=
      (northShift y (pos q.1 q.2.1 q.2.2), changedReturnTile μ p s b i)
    if crossesDown p w i then [translated, returnBridge μ p s b]
    else [translated]

def changedLoTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label := fun e =>
  if q = pos 7 1 0 ∧ e = zp then none
  else if q = pos 7 1 0 ∧ e = xp then
    some (.guide μ p (delta s b).2 .entrance)
  else t e

def nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  nativeReturnPath μ p s b ++
    ((if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b).map
      fun (q, t) => (q, changedLoTile μ p s b q t))

def nativeStationPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  readerPiece μ p s b ++ nativeStorePiece μ p s b ++
    nativeReturnPiece μ p s b

def forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let q := (delta s b).2
  fun e =>
    if e = xm then some (.guide μ p q .fork)
    else if e = zp then some (.north μ (.lo p q 3))
    else if e = yp then some (.resetStart μ p (resetToken q))
    else none

def stationPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  nativeStationPiece μ p s b ++ guidePiece μ p (delta s b).2 ++
    [(pos 31 1 0, forkTile μ p s b)]

abbrev StationParam := Mode × Parity × DState × Bool

abbrev StationIndex :=
  Sigma fun x : StationParam =>
    Fin (stationPiece x.1 x.2.1 x.2.2.1 x.2.2.2).length

def stationTile (i : StationIndex) : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  ((stationPiece i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2)[i.2.val]'i.2.isLt).2

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Tile.Construction.Family.Family Tile.Construction.Passes.Delay.Core.Label where
  Index := StationIndex
  fintype := stationIndexFintype
  gen := stationTile

/-- Family stock membership is a source path member, with duplicate
physical types identified by the image construction. -/
theorem mem_stationFamily_stock_iff
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    t ∈ stationFamily.stock ↔
      ∃ (μ : Mode) (p : Parity) (s : DState) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece μ p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨μ, p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece μ p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨μ, p, s, b, ((stationPiece μ p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece μ p s b)[i.val]'i.isLt ∈ stationPiece μ p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece μ p s b)[i.val]'i.isLt =
        (((stationPiece μ p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨μ, p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(μ, p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece μ p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Passes.Delay.Station



end

-- source: Tile.Construction.Passes.Tdm.StationShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.North

open Tile.Construction.Passes.Tdm.RouteFamily

def northCrossed (j : Pass) (mu : Mode) (p : Parity) (b : Bool) : String :=
  transitionLab j mu p b "np" [toString (if b then 9 else 13)]

def returnCrossed (j : Pass) (mu : Mode) (p : Parity) (b : Bool) : String :=
  transitionLab j mu p b "return"
    [toString (9 + (if p then 4 else 0) + (if b then 2 else 0))]

def outerShift (q : Position 3) : Position 3 :=
  pos (q 0) (q 1) (q 2 + if 13 ≤ q 1 then (-7 : Int) else 0)

def northBefore (p : Parity) : Position 3 := pos (storeX p) 12 2

def northAfter (p : Parity) : Position 3 := pos (storeX p) 13 2

def returnX (p : Parity) : Int := if p then 5 else 3

def returnBefore (p : Parity) : Position 3 := pos (returnX p) 13 3

def returnAfter (p : Parity) : Position 3 := pos (returnX p) 12 3

/-- Transform one already-north17-patched station move.  Only the four
outer-cut endpoints change faces; every upper endpoint also moves by -7 in
z. -/
def outerBaseMove (j : Pass) (mu : Mode) (p : Parity) (b : Bool)
    (m : Move) : Move :=
  let q := m.1
  let t := m.2
  let changed :=
    if q = northBefore p then
      withFace t yp (some (shearSpelling (northCrossed j mu p b) 0))
    else if q = northAfter p then
      withFace (withFace t ym none) zp
        (some (shearSpelling (northCrossed j mu p b) 7))
    else if q = returnBefore p then
      withFace t ym (some (shearSpelling (returnCrossed j mu p b) 0))
    else if q = returnAfter p then
      withFace (withFace t yp none) zm
        (some (shearSpelling (returnCrossed j mu p b) 7))
    else t
  (outerShift q, changed)

def outerBaseMoves (j : Pass) (mu : Mode) (p : Parity) (b : Bool) : List Move :=
  (nativeStation j mu p b).map (outerBaseMove j mu p b)

abbrev BaseParam := Params × Bool

abbrev BaseIndex := Σ q : BaseParam,
  Fin (outerBaseMoves q.1.1 q.1.2.1 q.1.2.2 q.2).length

/-- Every nonbridge physical type of the positioned station after the outer
shear endpoint edits. -/
def stationBaseFamily : Tile.Construction.Family.Family String where
  Index := BaseIndex
  fintype := inferInstance
  gen q :=
    (outerBaseMoves q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2)[q.2.val]'q.2.isLt |>.2

set_option backward.isDefEq.respectTransparency false in
inductive Crossing where
  | north
  | returning
  deriving DecidableEq, Fintype

def crossed (j : Pass) (mu : Mode) (p : Parity) (b : Bool) :
    Crossing → String
  | .north => northCrossed j mu p b
  | .returning => returnCrossed j mu p b

/-- Seven exact bridge types for either station crossing. -/
def bridgeTile (j : Pass) (mu : Mode) (p : Parity) (b : Bool)
    (c : Crossing) (k : Fin 7) : PhysicalTile 3 String :=
  match c with
  | .north =>
      if k.val = 0 then shearBridgeTile (crossed j mu p b c) 0 ym zm
      else shearBridgeTile (crossed j mu p b c) k.val zp zm
  | .returning =>
      if k.val = 0 then shearBridgeTile (crossed j mu p b c) 0 yp zp
      else shearBridgeTile (crossed j mu p b c) k.val zm zp

abbrev BridgeIndex := BaseParam × Crossing × Fin 7

def stationBridgeFamily : Tile.Construction.Family.Family String where
  Index := BridgeIndex
  fintype := inferInstance
  gen q := bridgeTile q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2

/-- The complete physical-type image of source-native stations after the
outer shear, including both Fin-7 bridge chains. -/
def shearedStationFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.union stationBaseFamily stationBridgeFamily

end Tile.Construction.Passes.Tdm.StationShear



end

-- source: Tile.Construction.Passes.Tdm.RouteShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.RouteFamily

set_option backward.isDefEq.respectTransparency false in
/-- The five source edges at which a single standard keyed route crosses the
shear cut: two in the first lower path, two in a middle lower path, and one
in the head. -/
inductive Crossing where
  | lowerFirstUp
  | lowerFirstDown
  | lowerMiddleUp
  | lowerMiddleDown
  | headUp
  deriving DecidableEq, Fintype

def crossed (j : Pass) (mu : Mode) (p : Parity) : Crossing → String
  | .lowerFirstUp => lowerEdge j mu p true 10
  | .lowerFirstDown => lowerEdge j mu p true 35
  | .lowerMiddleUp => lowerEdge j mu p false 10
  | .lowerMiddleDown => lowerEdge j mu p false 35
  | .headUp => headEdge j mu p 11

def shearLabel (j : Pass) (mu : Mode) (p : Parity)
    (c : Crossing) (k : Nat) : String :=
  shearSpelling (crossed j mu p c) k

def clearAndSet (t : PhysicalTile 3 String) (old bridge : Direction 3)
    (g : String) : PhysicalTile 3 String :=
  withFace (withFace t old none) bridge (some g)

/-- Route roles after the source shear has changed the five pairs of cut
endpoints. -/
def baseTile (j : Pass) (mu : Mode) (p : Parity) :
    Role → PhysicalTile 3 String
  | .lowerFirst i =>
      if i.val = 10 then
        withFace (lowerTile j mu p true i) yp
          (some (shearLabel j mu p .lowerFirstUp 0))
      else if i.val = 11 then
        clearAndSet (lowerTile j mu p true i) ym zp
          (shearLabel j mu p .lowerFirstUp 7)
      else if i.val = 35 then
        withFace (lowerTile j mu p true i) ym
          (some (shearLabel j mu p .lowerFirstDown 0))
      else if i.val = 36 then
        clearAndSet (lowerTile j mu p true i) yp zm
          (shearLabel j mu p .lowerFirstDown 7)
      else lowerTile j mu p true i
  | .lowerMiddle i =>
      if i.val = 10 then
        withFace (lowerTile j mu p false i) yp
          (some (shearLabel j mu p .lowerMiddleUp 0))
      else if i.val = 11 then
        clearAndSet (lowerTile j mu p false i) ym zp
          (shearLabel j mu p .lowerMiddleUp 7)
      else if i.val = 35 then
        withFace (lowerTile j mu p false i) ym
          (some (shearLabel j mu p .lowerMiddleDown 0))
      else if i.val = 36 then
        clearAndSet (lowerTile j mu p false i) yp zm
          (shearLabel j mu p .lowerMiddleDown 7)
      else lowerTile j mu p false i
  | .head i =>
      if i.val = 11 then
        withFace (headTile j mu p i) yp
          (some (shearLabel j mu p .headUp 0))
      else if i.val = 12 then
        clearAndSet (headTile j mu p i) ym zp
          (shearLabel j mu p .headUp 7)
      else headTile j mu p i
  | r => roleTile j mu p r

/-- Seven bridge roles per cut crossing.  At an upward crossing the first
bridge enters from `ym`; later bridge tiles enter from `zp`.  A downward
crossing is the reflected case. -/
def bridgeTile (j : Pass) (mu : Mode) (p : Parity)
    (c : Crossing) (k : Fin 7) : PhysicalTile 3 String :=
  match c with
  | .lowerFirstUp | .lowerMiddleUp | .headUp =>
      if k.val = 0 then
        shearBridgeTile (crossed j mu p c) 0 ym zm
      else
        shearBridgeTile (crossed j mu p c) k.val zp zm
  | .lowerFirstDown | .lowerMiddleDown =>
      if k.val = 0 then
        shearBridgeTile (crossed j mu p c) 0 yp zp
      else
        shearBridgeTile (crossed j mu p c) k.val zm zp

inductive ShearedRole where
  | base (r : Role)
  | bridge (c : Crossing) (k : Fin 7)
  deriving Fintype

def shearedRoleTile (j : Pass) (mu : Mode) (p : Parity) :
    ShearedRole → PhysicalTile 3 String
  | .base r => baseTile j mu p r
  | .bridge c k => bridgeTile j mu p c k

abbrev ShearedRouteIndex := Params × ShearedRole

/-- The complete finite physical-type family of a sheared standard keyed
return route.  Route length selects occurrences of the middle roles; it does
not add new tile types. -/
def shearedRouteFamily : Tile.Construction.Family.Family String where
  Index := ShearedRouteIndex
  fintype := inferInstance
  gen q := shearedRoleTile q.1.1 q.1.2.1 q.1.2.2 q.2

end Tile.Construction.Passes.Tdm.RouteShear



end

-- source: Tile.Construction.Passes.Lift.Lft1Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

def northShift (y : Int) (q : Position 3) : Position 3 :=
  pos (q 0) (q 1 + if y ≤ q 1 then 1 else 0) (q 2)

def storeBridge (p : Parity) (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 String :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  (pos (storeX p) y 2,
   tile2 ym (northPortSpell (.bridge tr 0 false))
     yp (northPortSpell (.bridge tr 0 true)))

def changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  fun e =>
    if q = pos (storeX p) (y - 1) 2 ∧ e = yp then
      some (northPortSpell (.bridge tr 0 false))
    else if q = pos (storeX p) y 2 ∧ e = ym then
      some (northPortSpell (.bridge tr 0 true))
    else t e

def nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let y := sourceStoreY (written s b)
  (rawStorePiece p s b).flatMap fun (q, t) =>
    let translated := (northShift y q, changedStoreTile p s b q t)
    if q = pos (storeX p) y 2 then [storeBridge p s b, translated]
    else [translated]

def returnBridge (p : Parity) (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 String :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  let x : Int := if p = .odd then 5 else 3
  (pos x y 3,
   tile2 yp (northPortSpell (.bridge tr 1 false))
     ym (northPortSpell (.bridge tr 1 true)))

def crossesDown (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let next := successor p w i
  decide (here.2.1 = sourceStoreY w ∧ next.2.1 = sourceStoreY w - 1)

def crossesIn (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let prev := predecessor p w i
  decide (here.2.1 = sourceStoreY w - 1 ∧ prev.2.1 = sourceStoreY w)

def changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : PhysicalTile 3 String :=
  let w := written s b
  let tr := transitionOf p s b
  let original := returnTile p s b i
  fun e =>
    if crossesDown p w i ∧ e = ym then
      some (northPortSpell (.bridge tr 1 false))
    else if crossesIn p w i ∧ e = yp then
      some (northPortSpell (.bridge tr 1 true))
    else original e

def nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let w := written s b
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated :=
      (northShift y (pos q.1 q.2.1 q.2.2), changedReturnTile p s b i)
    if crossesDown p w i then [translated, returnBridge p s b]
    else [translated]

def changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) : PhysicalTile 3 String := fun e =>
  if q = pos 7 1 0 ∧ e = zp then none
  else if q = pos 7 1 0 ∧ e = xp then
    some (guidePortSpell p (step s b) .entrance)
  else t e

def nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  nativeReturnPath p s b ++
    ((if p = .odd then oddLoTail p s b else evenLoTail p s b).map
      fun (q, t) => (q, changedLoTile p s b q t))

def nativeStationPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  readerPiece p s b ++ nativeStorePiece p s b ++ nativeReturnPiece p s b

def forkTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let q := step s b
  fun e =>
    if e = xm then some (guidePortSpell p q .fork)
    else if e = zp then some (northPortSpell (.lo p q 3))
    else if e = yp then some (resetStartSpell p q)
    else none

def stationPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  nativeStationPiece p s b ++ guidePiece p (step s b) ++
    [(pos 31 1 0, forkTile p s b)]

end Tile.Construction.Passes.Lift.Lft1Station



end

-- source: Tile.Construction.Passes.Delay.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRouteRoles

def delayFamily : Tile.Construction.Family.Family Tile.Construction.Passes.Delay.Core.Label :=
  stationFamily.union routeFamily

theorem mem_delayFamily_stock_iff
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    t ∈ delayFamily.stock ↔
      t ∈ stationFamily.stock ∨ t ∈ routeFamily.stock := by
  simp only [delayFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Passes.Delay.Inventory



end

-- source: Tile.Construction.Passes.Tdm.PassFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.PassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

namespace Guide

open Tile.Construction.Passes.Tdm.GuideFamily

open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint)

/-- Exact physical spelling of one structured guide connector after the
source's mode suffixing pass. -/
def relabel (q : Params) (g : GuidePort) : String :=
  modeSpell q.2.1 (guidePortSpell q.1 q.2.2 g)

/-- All 63 guide roles for three passes, two modes, and two parities, rendered
directly into the physical String alphabet. -/
def family : Tile.Construction.Family.Family String :=
  baseFamily.product Params (fun q t => GlueLift.liftTile (relabel q) t)

end Guide

open Tile.Construction.Passes.Tdm.StationShear

open Tile.Construction.Passes.Tdm.ForkFamily

open Tile.Construction.Passes.Tdm.RouteShear

/-- The complete finite physical-role image of a TDM component.  Family
union preserves duplicates only at the index level; `stock` is the exact
deduplicated physical tile set. -/
def componentFamily : Tile.Construction.Family.Family String :=
  ((shearedStationFamily.union Guide.family).union forkFamily).union
    shearedRouteFamily

end Tile.Construction.Passes.Tdm.PassFamily



end

-- source: Tile.Construction.Passes.Tdn.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.Route

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdn.Core

open Tile.Construction.Passes.Tdn.Station (shearBridgeTile)

open Tile.Construction.Family.F0Tdm (withFace)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Tdm.RouteFamily (serialTile)

abbrev Role := Tile.Construction.Passes.Tdm.RouteFamily.Role

abbrev Crossing := Tile.Construction.Passes.Tdm.RouteShear.Crossing

abbrev ShearedRole := Tile.Construction.Passes.Tdm.RouteShear.ShearedRole

def keyed (j : Pass) (base : String) : String :=
  base ++ "#" ++ keyName j

def routeLabel (j : Pass) (family : String)
    (fields : List String) : String :=
  keyed j ("c43-r1-" ++ family ++ "[" ++ String.intercalate "," fields ++ "]")

def tailEdge (j : Pass) (p : Parity) (i : Nat) : String :=
  routeLabel j "edge" ["tail",parityName p,toString i]

def tailFork (j : Pass) (p : Parity) : String :=
  routeLabel j "reset-tail-fork" [parityName p]

def lowerStart (j : Pass) (p : Parity) (first : Bool) : String :=
  routeLabel j "reset-lower"
    [parityName p, if first then "first" else "middle"]

def lowerEdge (j : Pass) (p : Parity)
    (first : Bool) (i : Nat) : String :=
  routeLabel j "edge"
    ["lower",parityName p,if first then "first" else "middle",toString i]

def westIn (j : Pass) (p : Parity) : String :=
  routeLabel j "reset-west-in" [parityName p]

def westEdge (j : Pass) (p : Parity) (i : Nat) : String :=
  routeLabel j "edge" ["west",parityName p,toString i]

def westArrive (j : Pass) (p : Parity) : String :=
  routeLabel j "reset-arrive" [parityName p]

def upperStart (j : Pass) (p : Parity) : String :=
  routeLabel j "reset-upper" [parityName p]

def headEdge (j : Pass) (p : Parity) (i : Nat) : String :=
  routeLabel j "edge" ["head",parityName p,toString i]

def tailTile (j : Pass) (p : Parity)
    (i : Fin (tailPoints 31 0 false).length) : PhysicalTile 3 String :=
  serialTile (tailPoints 31 0 false) (31,1,0) (resetStart j p)
    (tailEdge j p) (some (xm,tailFork j p)) i

def tailForkTile (j : Pass) (p : Parity) : PhysicalTile 3 String :=
  fun e =>
    if e = xp then some (tailFork j p)
    else if e = zm then some (lowerStart j p true)
    else if e = zp then some (upperStart j p)
    else none

def lowerTile (j : Pass) (p : Parity) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) : PhysicalTile 3 String :=
  serialTile (lowerPoints 31 0 first) (31,8,5)
    (lowerStart j p first) (lowerEdge j p first)
    (some (xm,westIn j p)) i

def westTile (j : Pass) (p : Parity)
    (i : Fin 30) : PhysicalTile 3 String := fun e =>
  let incoming := if i.val = 0 then westIn j p else westEdge j p (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then westEdge j p i.val
    else westArrive j p
  if e = xp then some incoming else if e = xm then some outgoing else none

def middleForkTile (j : Pass) (p : Parity) : PhysicalTile 3 String :=
  fun e =>
    if e = xp then some (westArrive j p)
    else if e = zm then some (lowerStart j p false)
    else if e = zp then some (upperStart j p)
    else none

def headTile (j : Pass) (p : Parity)
    (i : Fin (headPoints (-1) 0).length) : PhysicalTile 3 String :=
  serialTile (headPoints (-1) 0) (-1,8,5) (upperStart j p)
    (headEdge j p) (some (zp,nextLaunch j p)) i

def roleTile (j : Pass) (p : Parity) : Role → PhysicalTile 3 String
  | .tail i => tailTile j p i
  | .tailFork => tailForkTile j p
  | .lowerFirst i => lowerTile j p true i
  | .lowerMiddle i => lowerTile j p false i
  | .west i => westTile j p i
  | .middleFork => middleForkTile j p
  | .head i => headTile j p i

def crossed (j : Pass) (p : Parity) : Crossing → String
  | .lowerFirstUp => lowerEdge j p true 10
  | .lowerFirstDown => lowerEdge j p true 35
  | .lowerMiddleUp => lowerEdge j p false 10
  | .lowerMiddleDown => lowerEdge j p false 35
  | .headUp => headEdge j p 11

def shearLabel (j : Pass) (p : Parity)
    (c : Crossing) (k : Nat) : String :=
  shearSpelling (crossed j p c) k

def clearAndSet (t : PhysicalTile 3 String) (old bridge : Direction 3)
    (g : String) : PhysicalTile 3 String :=
  withFace (withFace t old none) bridge (some g)

/-- Route roles after the source shear has changed the five pairs of cut
endpoints. -/
def baseTile (j : Pass) (p : Parity) :
    Role → PhysicalTile 3 String
  | .lowerFirst i =>
      if i.val = 10 then
        withFace (lowerTile j p true i) yp
          (some (shearLabel j p .lowerFirstUp 0))
      else if i.val = 11 then
        clearAndSet (lowerTile j p true i) ym zp
          (shearLabel j p .lowerFirstUp 7)
      else if i.val = 35 then
        withFace (lowerTile j p true i) ym
          (some (shearLabel j p .lowerFirstDown 0))
      else if i.val = 36 then
        clearAndSet (lowerTile j p true i) yp zm
          (shearLabel j p .lowerFirstDown 7)
      else lowerTile j p true i
  | .lowerMiddle i =>
      if i.val = 10 then
        withFace (lowerTile j p false i) yp
          (some (shearLabel j p .lowerMiddleUp 0))
      else if i.val = 11 then
        clearAndSet (lowerTile j p false i) ym zp
          (shearLabel j p .lowerMiddleUp 7)
      else if i.val = 35 then
        withFace (lowerTile j p false i) ym
          (some (shearLabel j p .lowerMiddleDown 0))
      else if i.val = 36 then
        clearAndSet (lowerTile j p false i) yp zm
          (shearLabel j p .lowerMiddleDown 7)
      else lowerTile j p false i
  | .head i =>
      if i.val = 11 then
        withFace (headTile j p i) yp
          (some (shearLabel j p .headUp 0))
      else if i.val = 12 then
        clearAndSet (headTile j p i) ym zp
          (shearLabel j p .headUp 7)
      else headTile j p i
  | r => roleTile j p r

/-- Seven bridge roles per cut crossing.  At an upward crossing the first
bridge enters from `ym`; later bridge tiles enter from `zp`.  A downward
crossing is the reflected case. -/
def bridgeTile (j : Pass) (p : Parity)
    (c : Crossing) (k : Fin 7) : PhysicalTile 3 String :=
  match c with
  | .lowerFirstUp | .lowerMiddleUp | .headUp =>
      if k.val = 0 then
        shearBridgeTile (crossed j p c) 0 ym zm
      else
        shearBridgeTile (crossed j p c) k.val zp zm
  | .lowerFirstDown | .lowerMiddleDown =>
      if k.val = 0 then
        shearBridgeTile (crossed j p c) 0 yp zp
      else
        shearBridgeTile (crossed j p c) k.val zm zp

def shearedRoleTile (j : Pass) (p : Parity) :
    ShearedRole → PhysicalTile 3 String
  | .base r => baseTile j p r
  | .bridge c k => bridgeTile j p c k

abbrev ShearedRouteIndex := (Pass × Parity) × ShearedRole

/-- All keyed route roles, excluding the downstream LAND receiver. -/
def shearedRouteFamily : Tile.Construction.Family.Family String where
  Index := ShearedRouteIndex
  fintype := inferInstance
  gen q := shearedRoleTile q.1.1 q.1.2 q.2

theorem headTile_last_zp (j : Pass) (p : Parity) :
    headTile j p
      ⟨(headPoints (-1) 0).length - 1, by
        have : 0 < (headPoints (-1) 0).length := by decide
        omega⟩ zp = some (nextLaunch j p) := by
  let i : Fin (headPoints (-1) 0).length :=
    ⟨(headPoints (-1) 0).length - 1, by
      have : 0 < (headPoints (-1) 0).length := by decide
      omega⟩
  have hlast : ¬ i.val + 1 < (headPoints (-1) 0).length := by
    dsimp [i]
    omega
  have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Tdm.RouteFamily.point (headPoints (-1) 0) i)
      (Tile.Construction.Passes.Tdm.RouteFamily.prior (headPoints (-1) 0) (-1,8,5) i) ≠ zp := by
    decide
  have hni : zp ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Tdm.RouteFamily.point (headPoints (-1) 0) i)
      (Tile.Construction.Passes.Tdm.RouteFamily.prior (headPoints (-1) 0) (-1,8,5) i) := Ne.symm hin
  change headTile j p i zp = some (nextLaunch j p)
  simp [headTile,serialTile,hlast,hni]

end Tile.Construction.Passes.Tdn.Route



end


