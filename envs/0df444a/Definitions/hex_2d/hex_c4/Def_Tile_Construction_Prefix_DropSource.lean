-- Prove2me | Definitions.hex_2d.hex_c4.Def_Tile_Construction_Prefix_DropSource
-- name    : Tile_Construction_Prefix_DropSource
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:45:23.017594+00:00
-- url     : https://prove2.me/theorems/2dc40cd1-2268-4381-b3d8-695b6d80499f
-- title:
--   Tile.Construction.Prefix.DropSource
-- statement:
--   DRP identity-writer source renderer.
--
--   Definition layer of module `Tile.Construction.Prefix.DropSource` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/DropSource.lean

import Definitions.hex_ed.hex_a1.Def_Tile_Construction_Prefix_Decrement_grp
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

namespace Tile.Construction.Prefix.DropSource

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.NativeReturn (Pt toward)

def stateSpell (p : Parity) (s : State) : String :=
  paritySpell p ++ ":k" ++ "DRP.c"

def transitionSpell (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ stateSpell tr.parity tr.current ++ "," ++
    bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++ "," ++
    stateSpell tr.parity tr.next

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def northPortSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n.val ++ "]"
  | .bi p s => northBase <| "bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]"
  | .cp p s => northBase <| "cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]"
  | .branch p s b => northBase <|
      "branch[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .q p s b => northBase <|
      "q[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .d p s b => northBase <|
      "d[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .sa p s b => northBase <|
      "sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ transitionSpell tr ++ "," ++
        (match edge with
         | .saSa2 => "sa-sa2" | .saSb => "sa-sb" | .sbSc => "sb-sc") ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

def guidePortSpell (p : Parity) (s : State) : GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ paritySpell p ++ "," ++ "DRP.c" ++ "]"
  | .edge i => "c43-r1-edge[guide," ++ paritySpell p ++ "," ++
      "DRP.c" ++ "," ++ toString i.val ++ "]"
  | .fork => "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ "DRP.c" ++ "]"

/-- The DRP driver has one terminal key on its single identity state. -/
def labelSpell : Label → String
  | .north port => northPortSpell port
  | .guide p s port => guidePortSpell p s port
  | .resetStart p _ => "c43-r1-reset-start[" ++ paritySpell p ++ ",DRP.PFX]"

abbrev TileAt := Pt × PhysicalTile 3 String

def fromPosition (p : Position 3) : Pt := (p 0,p 1,p 2)

def add (a b : Pt) : Pt := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

def moved (d : Pt) (t : TileAt) : TileAt := (add t.1 d,t.2)

/-- Exact DRP station source: copied bit, unchanged DRP.c state, DRP.PFX fork. -/
def stationPiece (p b : Bool) : List TileAt :=
  (Tile.Construction.Prefix.ProbeStation.stationPiece p .bad b).map fun qt =>
    (fromPosition qt.1,fun e => (qt.2 e).map labelSpell)

/-- Source pfx inserts its marker after c43-r1- when present. -/
def prefixLabel (tag l : String) : String :=
  if l.startsWith "c43-r1-" then "c43-r1-" ++ tag ++ ":" ++ (l.drop 7).toString
  else tag ++ ":" ++ l

def relabel (tag : String) (t : TileAt) : TileAt :=
  (t.1,fun e => (t.2 e).map (prefixLabel tag))

def withFace (t : TileAt) (e : Direction 3) (l : Option String) : TileAt :=
  (t.1,fun f => if f=e then l else t.2 f)

/-- One serial restart source piece before the DRP keyed-route patches. -/
def resetPiece (p : Bool) (ph : Tile.Construction.Prefix.ProbeResetLN.Phase) : List TileAt :=
  (List.finRange (Tile.Construction.Prefix.ProbeResetLN.points ph).length).map fun i =>
    ((Tile.Construction.Prefix.ProbeResetLN.points ph)[i.val], fun e =>
      (Tile.Construction.Prefix.ProbeResetLN.serialTile p ph i e).map
          Tile.Construction.Prefix.ProbeResetLN.spell)

def resetFork (p first : Bool) : TileAt :=
  ((0,8,5), fun e =>
    (Tile.Construction.Prefix.ProbeResetLN.forkTile p first e).map
        Tile.Construction.Prefix.ProbeResetLN.spell)

/-- Raw keyed route ordered exactly as drp.keyed_route. The launch spelling on
the intermediate head is overwritten after keying, so it has no runtime role. -/
def routeRaw (p : Bool) (ox y : Int) (n : Nat) : List TileAt :=
  let last := ox + 32*(n:Int)-1
  let tail := (resetPiece p .tail ++ [resetFork p true]).map (moved (last,y,0))
  let lower := (List.range n).reverse.flatMap fun k =>
    let j : Nat := k+1
    let x := ox-1+32*(j:Int)
    ((resetPiece p (if j=n then .lowerFirst else .lowerMiddle) ++ resetPiece p .west).map
      (moved (x,y,0))) ++ [moved (x-32,y,0) (resetFork p false)]
  tail ++ lower ++ (resetPiece p .head).map (moved (ox-1,y,0))

/-- Key all route wires, restore the first reset-start, then publish only the
supplied final launch after DRP relabeling, as the Python source does. -/
def keyedRoute (p : Bool) (ox y : Int) (n : Nat) (launch : String) : List TileAt :=
  let raw := routeRaw p ox y n
  raw.zipIdx |>.map fun ti =>
    let keyed : TileAt := (ti.1.1,fun e => (ti.1.2 e).map (fun l => l ++ "#DRP.PFX"))
    let first := if ti.2=0 then withFace keyed ym
      (some ("c43-r1-reset-start[" ++ paritySpell p ++ ",DRP.PFX]")) else keyed
    let last := if ti.2+1=raw.length then withFace first zp none else first
    let named := relabel "DRP" last
    if ti.2+1=raw.length then withFace named zp (some launch) else named

/-- Original unsheared DRP pass, including the supplied external launch. -/
def passTiles (bits : List Bool) (ox y : Int) (launch : String) : List TileAt :=
  let stations := bits.zipIdx.flatMap fun bi =>
    (stationPiece false bi.1).map (fun t => relabel "DRP" (moved (ox+32*(bi.2:Int),y,0) t))
  stations ++ keyedRoute false ox y bits.length launch

/-- DRP7 relabel keeps the supplied external launch unchanged. -/
def relabel7 (launch : String) (t : TileAt) : TileAt :=
  (t.1, fun e => (t.2 e).map fun l => if l=launch then l else prefixLabel "DRP7" l)

def lift (y : Int) (p : Pt) : Pt :=
  (p.1,p.2.1,p.2.2 + if p.2.1 < y+13 then 7 else 0)

def distance (a b : Pt) : Nat :=
  (a.1-b.1).natAbs + (a.2.1-b.2.1).natAbs + (a.2.2-b.2.2).natAbs

def bridgeLabel (g : String) (k : Nat) : String :=
  "DRP7:dz[" ++ g ++ "," ++ toString k ++ "]"

/-- The source crossing asserts seven vertical positions and a shared source
wire. Returning none preserves assertion failure instead of fabricating glue.
The accumulator is reversed, so its head is the last emitted physical tile. -/
def shearStep (y : Int) (previous : Option TileAt) (rev : List TileAt)
    (t : TileAt) : Option (List TileAt) :=
  let b : TileAt := (lift y t.1,t.2)
  match previous, rev with
  | some olda, a::rest =>
    if distance b.1 a.1 = 1 then some (b::rev) else
    let di := toward olda.1 t.1
    let od := toward t.1 olda.1
    match olda.2 di with
    | none => none
    | some g =>
      if t.2 od ≠ some g then none else
      let z0 := a.1.2.2
      let z1 := b.1.2.2
      let step : Int := if z1 > z0 then 1 else -1
      if (z1-z0).natAbs ≠ 7 then none else
      let pts : List Pt := (List.range 7).map fun (k : Nat) => (b.1.1,b.1.2.1,z0+step*(k:Int))
      let bridges := (List.finRange 7).map fun j =>
        let q := pts[j.val]'(by simpa [pts] using j.isLt)
        let prev := if h : j.val=0 then a.1 else pts[j.val-1]'(by simp [pts]; omega)
        let next := if h : j.val+1<7 then pts[j.val+1]'(by simpa [pts] using h) else b.1
        (q, fun e => if e=toward q next then some (bridgeLabel g (j.val+1))
          else if e=toward q prev then some (bridgeLabel g j.val) else none)
      let ap := withFace a di (some (bridgeLabel g 0))
      let endpoint := (b.1.1,b.1.2.1,z0+step*6)
      let bp := withFace (withFace b od none) (toward b.1 endpoint) (some (bridgeLabel g 7))
      some (bp :: (bridges.reverse ++ ap::rest))
  | _, _ => some (b::rev)

/-- Exact sequential shear, retaining the original predecessor for each source
edge while allowing the most recent emitted tile to be patched. -/
def shearAux (y : Int) (previous : Option TileAt) (rev : List TileAt) :
    List TileAt → Option (List TileAt)
  | [] => some rev.reverse
  | t::ts => (shearStep y previous rev t).bind fun next => shearAux y (some t) next ts

def shear (y : Int) (tiles : List TileAt) : Option (List TileAt) :=
  shearAux y none [] tiles

/-- No-mutation drop7.writer, parameterized by the actual consumer launch. -/
def writer (bits : List Bool) (ox y : Int) (launch : String) : Option (List TileAt) :=
  shear y ((passTiles bits ox y launch).map (relabel7 launch))

/-- The private replay applies this only after shear, preserving its launch. -/
def privateTile (launch : String) (t : TileAt) : TileAt :=
  (t.1,fun e => (t.2 e).map fun l =>
    if l=launch then l else "DRP7_Q6SER_PRIVATE:" ++ l)

end Tile.Construction.Prefix.DropSource


