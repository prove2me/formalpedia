-- Prove2me | Definitions.hex_87.hex_83.Def_Tile_Construction_Prefix_StockTailDrop
-- name    : Tile_Construction_Prefix_StockTailDrop
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:10:55.010791+00:00
-- url     : https://prove2.me/theorems/8783574b-997c-4969-a189-a6f69f83c15a
-- title:
--   Tile.Construction.Prefix.StockTailDrop
-- statement:
--   The DROP7 writer with typed labels.
--
--   Definition layer of module `Tile.Construction.Prefix.StockTailDrop` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StockTailDrop.lean

import Definitions.hex_f5.hex_dd.Def_Tile_Construction_Prefix_StockProbeLabels_grp
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockTail

/-- The index of a PROBE6 reset phase. -/
def phIdx : Tile.Construction.Prefix.ProbeResetLN.Phase → Nat
  | .tail => 0 | .lowerFirst => 1 | .lowerMiddle => 2 | .west => 3 | .head => 4 | .bridge => 5

def phOf : Nat → Tile.Construction.Prefix.ProbeResetLN.Phase
  | 0 => .tail | 1 => .lowerFirst | 2 => .lowerMiddle | 3 => .west | 4 => .head | _ => .bridge

/-- A PROBE6 reset port as a number: a tag below 32 and a payload. -/
def encR : Tile.Construction.Prefix.ProbeResetLN.Port → Nat
  | .edge p ph i => 32 * (6 * i + phIdx ph) + (if p then 1 else 0)
  | .continueIn p => 2 + (if p then 1 else 0)
  | .terminalIn p => 4 + (if p then 1 else 0)
  | .tailFork p => 6 + (if p then 1 else 0)
  | .lower p first => 8 + (if p then 1 else 0) + (if first then 2 else 0)
  | .westIn p => 12 + (if p then 1 else 0)
  | .arrive p => 14 + (if p then 1 else 0)
  | .upper p => 16 + (if p then 1 else 0)
  | .launch p => 18 + (if p then 1 else 0)
  | .r2 => 20

def decR (c : Nat) : Option Tile.Construction.Prefix.ProbeResetLN.Port :=
  let t := c % 32
  let n := c / 32
  if t < 2 then some (.edge (t = 1) (phOf (n % 6)) (n / 6))
  else if n ≠ 0 then none
  else match t with
    | 2 => some (.continueIn false) | 3 => some (.continueIn true)
    | 4 => some (.terminalIn false) | 5 => some (.terminalIn true)
    | 6 => some (.tailFork false) | 7 => some (.tailFork true)
    | 8 => some (.lower false false) | 9 => some (.lower true false)
    | 10 => some (.lower false true) | 11 => some (.lower true true)
    | 12 => some (.westIn false) | 13 => some (.westIn true)
    | 14 => some (.arrive false) | 15 => some (.arrive true)
    | 16 => some (.upper false) | 17 => some (.upper true)
    | 18 => some (.launch false) | 19 => some (.launch true)
    | 20 => some .r2
    | _ => none

end Tile.Construction.Prefix.StockTail

namespace Tile.Construction.Prefix.StockTailDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- A label of the DRP pass before the DRP7 shear. A station's reset start is the route's reset
start. -/
inductive DBase where
  | st (l : Tile.Construction.Prefix.ProbeReader.Label)
  | rs (p : Tile.Construction.Prefix.ProbeResetLN.Port)
  | start
  deriving DecidableEq

/-- A label of the DROP7 writer. -/
inductive DLab where
  | base (g : DBase)
  | dz (g : DBase) (k : Nat)
  | launch
  deriving DecidableEq

abbrev Pt := Tile.Construction.Prefix.NativeReturn.Pt

abbrev TAt := Pt × PhysicalTile 3 DLab

def ofStation : Tile.Construction.Prefix.ProbeReader.Label → DLab
  | .resetStart _ _ => .base .start
  | l => .base (.st l)

def moved (d : Pt) (t : TAt) : TAt := (Tile.Construction.Prefix.DropSource.add t.1 d, t.2)

def withFace (t : TAt) (e : Direction 3) (l : Option DLab) : TAt :=
  (t.1, fun f => if f = e then l else t.2 f)

/-- `Tile.Construction.Prefix.DropSource.stationPiece false b`. -/
def stationPiece (b : Bool) : List TAt :=
  (Tile.Construction.Prefix.ProbeStation.stationPiece false .bad b).map fun qt =>
    (Tile.Construction.Prefix.DropSource.fromPosition qt.1, fun e => (qt.2 e).map ofStation)

/-- `Tile.Construction.Prefix.DropSource.resetPiece`. -/
def resetPiece (p : Bool) (ph : Tile.Construction.Prefix.ProbeResetLN.Phase) : List TAt :=
  (List.finRange (Tile.Construction.Prefix.ProbeResetLN.points ph).length).map fun i =>
    ((Tile.Construction.Prefix.ProbeResetLN.points ph)[i.val], fun e =>
      (Tile.Construction.Prefix.ProbeResetLN.serialTile p ph i e).map fun q => .base (.rs q))

/-- `Tile.Construction.Prefix.DropSource.resetFork`. -/
def resetFork (p first : Bool) : TAt :=
  ((0,8,5), fun e => (Tile.Construction.Prefix.ProbeResetLN.forkTile p first e).map fun q => .base
      (.rs q))

/-- `Tile.Construction.Prefix.DropSource.routeRaw`. -/
def routeRaw (p : Bool) (ox y : Int) (n : Nat) : List TAt :=
  let last := ox + 32*(n:Int)-1
  let tail := (resetPiece p .tail ++ [resetFork p true]).map (moved (last,y,0))
  let lower := (List.range n).reverse.flatMap fun k =>
    let j : Nat := k+1
    let x := ox-1+32*(j:Int)
    ((resetPiece p (if j=n then .lowerFirst else .lowerMiddle) ++ resetPiece p .west).map
      (moved (x,y,0))) ++ [moved (x-32,y,0) (resetFork p false)]
  tail ++ lower ++ (resetPiece p .head).map (moved (ox-1,y,0))

/-- `Tile.Construction.Prefix.DropSource.keyedRoute`: the first tile receives the reset start, the
last publishes the launch. -/
def keyedRoute (p : Bool) (ox y : Int) (n : Nat) : List TAt :=
  let raw := routeRaw p ox y n
  raw.zipIdx.map fun ti =>
    let first := if ti.2 = 0 then withFace ti.1 ym (some (.base .start)) else ti.1
    if ti.2 + 1 = raw.length then withFace first zp (some .launch) else first

/-- `Tile.Construction.Prefix.DropSource.passTiles`. -/
def passTiles (bits : List Bool) (ox y : Int) : List TAt :=
  let stations := bits.zipIdx.flatMap fun bi =>
    (stationPiece bi.1).map (moved (ox+32*(bi.2:Int),y,0))
  stations ++ keyedRoute false ox y bits.length

/-- `Tile.Construction.Prefix.DropSource.shearStep`, on typed labels. -/
def shearStep (y : Int) (previous : Option TAt) (rev : List TAt) (t : TAt) : Option (List TAt) :=
  let b : TAt := (Tile.Construction.Prefix.DropSource.lift y t.1, t.2)
  match previous, rev with
  | some olda, a::rest =>
    if Tile.Construction.Prefix.DropSource.distance b.1 a.1 = 1 then some (b::rev) else
    let di := Tile.Construction.Prefix.NativeReturn.toward olda.1 t.1
    let od := Tile.Construction.Prefix.NativeReturn.toward t.1 olda.1
    match olda.2 di with
    | some (.base g) =>
      if t.2 od ≠ some (.base g) then none else
      let z0 := a.1.2.2
      let z1 := b.1.2.2
      let step : Int := if z1 > z0 then 1 else -1
      if (z1-z0).natAbs ≠ 7 then none else
      let pts : List Pt := (List.range 7).map fun (k : Nat) => (b.1.1,b.1.2.1,z0+step*(k:Int))
      let bridges := (List.finRange 7).map fun j =>
        let q := pts[j.val]'(by simp [pts])
        let prev := if h : j.val=0 then a.1 else pts[j.val-1]'(by simp [pts]; omega)
        let next := if h : j.val+1<7 then pts[j.val+1]'(by simpa [pts] using h) else b.1
        ((q, fun e => if e = Tile.Construction.Prefix.NativeReturn.toward q next then some (.dz g
            (j.val+1))
          else if e = Tile.Construction.Prefix.NativeReturn.toward q prev then
                  some (.dz g j.val) else none) : TAt)
      let ap := withFace a di (some (.dz g 0))
      let endpoint : Pt := (b.1.1,b.1.2.1,z0+step*6)
      let bp := withFace (withFace b od none) (Tile.Construction.Prefix.NativeReturn.toward b.1
          endpoint) (some (.dz g 7))
      some (bp :: (bridges.reverse ++ ap::rest))
    | _ => none
  | _, _ => some (b::rev)

def shearAux (y : Int) (previous : Option TAt) (rev : List TAt) : List TAt → Option (List TAt)
  | [] => some rev.reverse
  | t::ts => (shearStep y previous rev t).bind fun next => shearAux y (some t) next ts

/-- `Tile.Construction.Prefix.DropSource.writer`, on typed labels. -/
def writer (bits : List Bool) (ox y : Int) : Option (List TAt) :=
  shearAux y none [] (passTiles bits ox y)

/-- The writer of the two-bit word: the distinct tiles of both DROP7 writers of the stock. -/
def writer2 : List TAt := (writer [true, false] 0 0).getD []

def spellBase : DBase → String
  | .st l => Tile.Construction.Prefix.DropSource.labelSpell l
  | .rs p => Tile.Construction.Prefix.ProbeResetLN.spell p ++ "#DRP.PFX"
  | .start => "c43-r1-reset-start[e,DRP.PFX]"

def encB : DBase → Nat
  | .st l => 4 * Tile.Construction.Prefix.StockProbeLabels.enc l
  | .rs p => 4 * Tile.Construction.Prefix.StockTail.encR p + 1
  | .start => 2

def decB (c : Nat) : Option DBase :=
  match c % 4 with
  | 0 => (Tile.Construction.Prefix.StockProbeLabels.dec (c / 4)).map .st
  | 1 => (Tile.Construction.Prefix.StockTail.decR (c / 4)).map .rs
  | 2 => if c = 2 then some .start else none
  | _ => none

def smallB : DBase → Bool
  | .st l => Tile.Construction.Prefix.StockProbeLabels.small l
  | _ => true

def encD : DLab → Nat
  | .base g => 4 * encB g
  | .dz g k => 4 * (8 * encB g + k) + 1
  | .launch => 2

def decD (c : Nat) : Option DLab :=
  match c % 4 with
  | 0 => (decB (c / 4)).map .base
  | 1 => (decB (c / 4 / 8)).map fun g => .dz g (c / 4 % 8)
  | 2 => if c = 2 then some .launch else none
  | _ => none

def smallD : DLab → Bool
  | .base g => smallB g
  | .dz g k => smallB g && decide (k < 8)
  | .launch => true

end Tile.Construction.Prefix.StockTailDrop


