-- Prove2me | Definitions.hex_72.hex_72.Def_Tile_Construction_Travel_TrvStation_grp
-- name    : Tile_Construction_Travel_TrvStation_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:22:21.0976+00:00
-- url     : https://prove2.me/theorems/7272c835-dd58-4a52-b260-d617b3910181
-- title:
--   Travel.TrvStation and 5 more modules
-- statement:
--   Definition layer of 6 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Travel.TrvSpelling`, `Tile.Construction.Travel.TrvReader`, `Tile.Construction.Travel.TrvGuide`, `Tile.Construction.Travel.TrvStore`, `Tile.Construction.Travel.TrvReturn`, `Tile.Construction.Travel.TrvStation`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvSpelling.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvReader.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvGuide.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvStore.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvReturn.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvStation.lean

import Definitions.hex_48.hex_7c.Def_Tile_Construction_Travel_TrvControl
import Definitions.hex_b3.hex_39.Def_Tile_Construction_Passes_Tdn_Route_grp
import Mathlib.Tactic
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- source: Tile.Construction.Travel.TrvSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

def paritySpell : Parity → String
  | .even => "e"
  | .odd => "o"

def bitSpell (b : Bool) : String := if b then "1" else "0"

structure Transition where
  parity : Parity
  current : State
  readBit : Bool
  writtenBit : Bool
  next : State
  deriving DecidableEq, Repr

def transitionOf (p : Parity) (s : State) (b : Bool) : Transition where
  parity := p
  current := s
  readBit := b
  writtenBit := written s b
  next := step s b

/-- The state token passed to `c3_row_repair`: parity is part of the private
station state, while the bounded control name remains the patched TRV name. -/
def sourceStateName (p : Parity) (s : State) : String :=
  paritySpell p ++ ":k" ++ Tile.Construction.Travel.TrvControl.sourceStateName s

def transitionTuple (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ sourceStateName tr.parity tr.current ++
    "," ++ bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++
    "," ++ sourceStateName tr.parity tr.next

inductive StoreEdge where
  | saSa2 | saSb | sbSc
  deriving DecidableEq, Repr

def storeEdgeSpell : StoreEdge → String
  | .saSa2 => "sa-sa2"
  | .saSb => "sa-sb"
  | .sbSc => "sb-sc"

inductive NorthPort where
  | lo (parity : Parity) (state : State) (level : Nat)
  | ln (parity : Parity) (state : State) (edge : Fin 2)
  | bi (parity : Parity) (state : State)
  | cp (parity : Parity) (state : State)
  | branch (parity : Parity) (state : State) (bit : Bool)
  | q (parity : Parity) (state : State) (bit : Bool)
  | d (parity : Parity) (state : State) (bit : Bool)
  | sa (parity : Parity) (state : State) (readBit : Bool)
  | store (transition : Transition) (edge : StoreEdge)
  | northPath (transition : Transition) (edge : Nat)
  | evenJog (transition : Transition) (edge : Fin 2)
  | evenDrop (transition : Transition) (edge : Fin 2)
  | oddRepair (transition : Transition) (edge : Nat)
  | returnPath (transition : Transition) (edge : Nat)
  | bridge (transition : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq, Repr

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def northPortSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        toString n.val ++ "]"
  | .bi p s => northBase <|
      "bi[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "]"
  | .cp p s => northBase <|
      "cp[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "]"
  | .branch p s b => northBase <|
      "branch[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .q p s b => northBase <|
      "q[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .d p s b => northBase <|
      "d[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .sa p s b => northBase <|
      "sa[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ transitionTuple tr ++ "," ++ storeEdgeSpell edge ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ transitionTuple tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ transitionTuple tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-north[north17[bridge," ++ transitionTuple tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

inductive GuidePort where
  | entrance | edge (i : Fin 62) | fork
  deriving DecidableEq, Repr

/-- Guide spellings use the target driver's unprefixed TRV state name, as in
`native_and_guide`; the parity-private `e:k`/`o:k` token is confined to the
north17 station. -/
def guidePortSpell (p : Parity) (next : State) : GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ paritySpell p ++ "," ++
      Tile.Construction.Travel.TrvControl.sourceStateName next ++ "]"
  | .edge i => "c43-r1-edge[guide," ++ paritySpell p ++ "," ++
      Tile.Construction.Travel.TrvControl.sourceStateName next ++ "," ++ toString i.val ++ "]"
  | .fork => "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++
      Tile.Construction.Travel.TrvControl.sourceStateName next ++ "]"

def resetTokenSpell (s : State) : String :=
  match finalKey s with
  | some (.live key) => keyName key
  | some .dormantBad => "dormant-bad"
  | none => "dormant-" ++ Tile.Construction.Travel.TrvControl.sourceStateName s

def resetStartSpell (p : Parity) (s : State) : String :=
  "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetTokenSpell s ++ "]"

end Tile.Construction.Travel.TrvSpelling



end

-- source: Tile.Construction.Travel.TrvReader
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

set_option backward.isDefEq.respectTransparency false in
inductive Role where
  | lu | ln | pb | bl | en | branch | branchBack | branchLow
  deriving DecidableEq, Fintype

def branchY (b : Bool) : Int := if b then 2 else 0

def readerPos (b : Bool) : Role → Position 3
  | .lu => pos (-1) 1 1
  | .ln => pos 0 1 1
  | .pb => pos 1 1 1
  | .bl => pos 1 1 0
  | .en => pos 2 1 0
  | .branch => pos 2 (branchY b) 0
  | .branchBack => pos 1 (branchY b) 0
  | .branchLow => pos 1 (if b then 3 else -1) 0

def readerTile (p : Parity) (s : State) (b : Bool) :
    Role → PhysicalTile 3 String
  | .lu => fun e =>
      if e = zm then some (northPortSpell (.lo p s 3))
      else if e = xp then some (northPortSpell (.ln p s 0)) else none
  | .ln => fun e =>
      if e = xm then some (northPortSpell (.ln p s 0))
      else if e = xp then some (northPortSpell (.ln p s 1)) else none
  | .pb => fun e =>
      if e = xm then some (northPortSpell (.ln p s 1))
      else if e = zm then some (northPortSpell (.bi p s)) else none
  | .bl => fun e =>
      if e = zp then some (northPortSpell (.bi p s))
      else if e = xp then some (northPortSpell (.cp p s)) else none
  | .en => fun e =>
      if e = xm then some (northPortSpell (.cp p s))
      else if e = ym then some (northPortSpell (.branch p s false))
      else if e = yp then some (northPortSpell (.branch p s true)) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (northPortSpell (.branch p s b))
      else if e = xm then some (northPortSpell (.q p s b)) else none
  | .branchBack => fun e =>
      if e = xp then some (northPortSpell (.q p s b))
      else if e = (if b then yp else ym) then some (northPortSpell (.d p s b)) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (northPortSpell (.d p s b))
      else if e = xm then some (northPortSpell (.sa p s b)) else none

def readerPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTile p s b role)

end Tile.Construction.Travel.TrvReader



end

-- source: Tile.Construction.Travel.TrvGuide
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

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

end Tile.Construction.Travel.TrvGuide



end

-- source: Tile.Construction.Travel.TrvStore
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

abbrev sourceStartY := Tile.Construction.Passes.Delay.Store.sourceStartY

abbrev sourceStoreY := Tile.Construction.Passes.Delay.Store.sourceStoreY

abbrev northRunCount := Tile.Construction.Passes.Delay.Store.northRunCount

def storeX (p : Parity) : Int := if p = .odd then -1 else 0

def tile2 (d₁ : Direction 3) (g₁ : String)
    (d₂ : Direction 3) (g₂ : String) : PhysicalTile 3 String := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def startTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  if p = .odd then
    tile2 xp (northPortSpell (.sa p s b)) xm (northPortSpell (.store tr .saSa2))
  else
    tile2 xp (northPortSpell (.sa p s b)) zp (northPortSpell (.store tr .saSb))

def startSecondTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 xp (northPortSpell (.store tr .saSa2)) zp (northPortSpell (.store tr .saSb))

def bridgeStartTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 zm (northPortSpell (.store tr .saSb)) zp (northPortSpell (.store tr .sbSc))

def northCornerTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 zm (northPortSpell (.store tr .sbSc)) yp (northPortSpell (.northPath tr 0))

def northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (written s b))) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 ym (northPortSpell (.northPath tr i.val))
    yp (northPortSpell (.northPath tr (i.val + 1)))

def evenTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  let k := northRunCount b (written s b)
  [(pos 0 y 2, tile2 ym (northPortSpell (.northPath tr k))
      xp (northPortSpell (.evenJog tr 0))),
   (pos 1 y 2, tile2 xm (northPortSpell (.evenJog tr 0))
      xp (northPortSpell (.evenJog tr 1))),
   (pos 2 y 2, tile2 xm (northPortSpell (.evenJog tr 1))
      zm (northPortSpell (.evenDrop tr 0))),
   (pos 2 y 1, tile2 zp (northPortSpell (.evenDrop tr 0))
      zm (northPortSpell (.evenDrop tr 1))),
   (pos 2 y 0, tile2 zp (northPortSpell (.evenDrop tr 1))
      xp (northPortSpell (.returnPath tr 0)))]

def oddTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  let k := northRunCount b (written s b)
  [(pos (-1) y 2, tile2 ym (northPortSpell (.northPath tr k))
      zm (northPortSpell (.oddRepair tr 0))),
   (pos (-1) y 1, tile2 zp (northPortSpell (.oddRepair tr 0))
      xp (northPortSpell (.oddRepair tr 1))),
   (pos 0 y 1, tile2 xm (northPortSpell (.oddRepair tr 1))
      xp (northPortSpell (.oddRepair tr 2))),
   (pos 1 y 1, tile2 xm (northPortSpell (.oddRepair tr 2))
      xp (northPortSpell (.oddRepair tr 3))),
   (pos 2 y 1, tile2 xm (northPortSpell (.oddRepair tr 3))
      zm (northPortSpell (.oddRepair tr 4))),
   (pos 2 y 0, tile2 zp (northPortSpell (.oddRepair tr 4))
      xp (northPortSpell (.returnPath tr 0)))]

def rawStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTile p s b)] ++
    (if p = .odd then [(pos (-1) ys 0, startSecondTile p s b)] else []) ++
    [(pos x ys 1, bridgeStartTile p s b),
     (pos x ys 2, northCornerTile p s b)]
  let run := (List.finRange (northRunCount b (written s b))).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTile p s b i)
  start ++ run ++ if p = .odd then oddTerminal p s b else evenTerminal p s b

end Tile.Construction.Travel.TrvStore



end

-- source: Tile.Construction.Travel.TrvReturn
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvStore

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

end Tile.Construction.Travel.TrvReturn



end

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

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

abbrev StationParam := Parity × State × Bool

abbrev StationIndex :=
  Sigma fun x : StationParam => Fin (stationPiece x.1 x.2.1 x.2.2).length

def stationTile (i : StationIndex) : PhysicalTile 3 String :=
  ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Tile.Construction.Family.Family String where
  Index := StationIndex
  fintype := stationIndexFintype
  gen := stationTile

end Tile.Construction.Travel.TrvStation



end


