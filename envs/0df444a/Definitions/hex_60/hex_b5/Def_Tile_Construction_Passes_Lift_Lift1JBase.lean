-- Prove2me | Definitions.hex_60.hex_b5.Def_Tile_Construction_Passes_Lift_Lift1JBase
-- name    : Tile_Construction_Passes_Lift_Lift1JBase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:32:13.821226+00:00
-- url     : https://prove2.me/theorems/60b53760-8c28-4a36-bae3-3011b3959f13
-- title:
--   Tile.Construction.Passes.Lift.Lift1JBase
-- statement:
--   The typed LIFT_1 station generator (sections 1–7 and 12 of `Tile.Construction.Passes.Lift.Lift1J`).
--
--   Definition layer of module `Tile.Construction.Passes.Lift.Lift1JBase` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lift1JBase.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_5b.hex_34.Def_Tile_Construction_Passes_Lift_Lft1Shear
import Definitions.hex_d8.hex_fa.Def_Tile_Construction_Passes_Out_BtermLiftJCell
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

abbrev SMove := Tile.Construction.Passes.Lift.Lft1Shear.Move

/-- Context-free labels of one LIFT_1 station. -/
inductive LL
  | lo (nxt : Bool) (n : ℕ)
  | ln (e : Fin 2)
  | bi
  | cp
  | branch (b : Bool)
  | q (b : Bool)
  | d (b : Bool)
  | sa (b : Bool)
  | store (e : StoreEdge)
  | northPath (n : ℕ)
  | evenJog (e : Fin 2)
  | evenDrop (e : Fin 2)
  | oddRepair (n : ℕ)
  | returnPath (n : ℕ)
  | bridge (k : Fin 2) (out : Bool)
  | guide (g : GuidePort)
  | reset
  | shear (l : LL) (k : ℕ)
  | missing
  deriving DecidableEq

/-- Base spelling of the non-shear labels in the context `(p, s, b)`. -/
def baseL (p : Parity) (s : State) (b : Bool) : LL → String
  | .lo nxt n => northPortSpell (.lo p (if nxt then step s b else s) n)
  | .ln e => northPortSpell (.ln p s e)
  | .bi => northPortSpell (.bi p s)
  | .cp => northPortSpell (.cp p s)
  | .branch b' => northPortSpell (.branch p s b')
  | .q b' => northPortSpell (.q p s b')
  | .d b' => northPortSpell (.d p s b')
  | .sa b' => northPortSpell (.sa p s b')
  | .store e => northPortSpell (.store (transitionOf p s b) e)
  | .northPath n => northPortSpell (.northPath (transitionOf p s b) n)
  | .evenJog e => northPortSpell (.evenJog (transitionOf p s b) e)
  | .evenDrop e => northPortSpell (.evenDrop (transitionOf p s b) e)
  | .oddRepair n => northPortSpell (.oddRepair (transitionOf p s b) n)
  | .returnPath n => northPortSpell (.returnPath (transitionOf p s b) n)
  | .bridge k o => northPortSpell (.bridge (transitionOf p s b) k o)
  | .guide g => guidePortSpell p (step s b) g
  | .reset => resetStartSpell p (step s b)
  | .shear _ _ => ""
  | .missing => ""

/-- Spelling with the source shear labels (`lift.py:shear`, `fam_tag = "lft"`). -/
def spellW (g : LL → String) : LL → String
  | .shear l k => Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (spellW g l) k
  | .missing => "<missing-crossing>"
  | l => g l

/-- The source spelling of a LIFT_1 local label in context `(p, s, b)`. -/
def spellC (p : Parity) (s : State) (b : Bool) : LL → String := spellW (baseL p s b)

/-- Relabel a tile. -/
def relabel {α β : Type} (g : α → β) (t : PhysicalTile 3 α) : PhysicalTile 3 β :=
  fun e => (t e).map g

/-- Relabel a move. -/
def relabelMove {α β : Type} (g : α → β) (m : Position 3 × PhysicalTile 3 α) :
    Position 3 × PhysicalTile 3 β := (m.1, relabel g m.2)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Reader.readerTile`. -/
def readerTileL (b : Bool) : Role → PhysicalTile 3 LL
  | .lu => fun e =>
      if e = zm then some (.lo false 3)
      else if e = xp then some (.ln 0) else none
  | .ln => fun e =>
      if e = xm then some (.ln 0)
      else if e = xp then some (.ln 1) else none
  | .pb => fun e =>
      if e = xm then some (.ln 1)
      else if e = zm then some .bi else none
  | .bl => fun e =>
      if e = zp then some .bi
      else if e = xp then some .cp else none
  | .en => fun e =>
      if e = xm then some .cp
      else if e = ym then some (.branch false)
      else if e = yp then some (.branch true) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (.branch b)
      else if e = xm then some (.q b) else none
  | .branchBack => fun e =>
      if e = xp then some (.q b)
      else if e = (if b then yp else ym) then some (.d b) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (.d b)
      else if e = xm then some (.sa b) else none

def readerPieceL (b : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTileL b role)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Store.tile2`. -/
def tile2L (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3) (g₂ : LL) : PhysicalTile 3 LL :=
  fun e => if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def startTileL (p : Parity) (b : Bool) : PhysicalTile 3 LL :=
  if p = .odd then tile2L xp (.sa b) xm (.store .saSa2)
  else tile2L xp (.sa b) zp (.store .saSb)

def startSecondTileL : PhysicalTile 3 LL := tile2L xp (.store .saSa2) zp (.store .saSb)

def bridgeStartTileL : PhysicalTile 3 LL := tile2L zm (.store .saSb) zp (.store .sbSc)

def northCornerTileL : PhysicalTile 3 LL := tile2L zm (.store .sbSc) yp (.northPath 0)

def northRunTileL (i : ℕ) : PhysicalTile 3 LL := tile2L ym (.northPath i) yp (.northPath (i + 1))

def evenTerminalL (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  let y := sourceStoreY w
  let k := northRunCount b w
  [(pos 0 y 2, tile2L ym (.northPath k) xp (.evenJog 0)),
   (pos 1 y 2, tile2L xm (.evenJog 0) xp (.evenJog 1)),
   (pos 2 y 2, tile2L xm (.evenJog 1) zm (.evenDrop 0)),
   (pos 2 y 1, tile2L zp (.evenDrop 0) zm (.evenDrop 1)),
   (pos 2 y 0, tile2L zp (.evenDrop 1) xp (.returnPath 0))]

def oddTerminalL (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  let y := sourceStoreY w
  let k := northRunCount b w
  [(pos (-1) y 2, tile2L ym (.northPath k) zm (.oddRepair 0)),
   (pos (-1) y 1, tile2L zp (.oddRepair 0) xp (.oddRepair 1)),
   (pos 0 y 1, tile2L xm (.oddRepair 1) xp (.oddRepair 2)),
   (pos 1 y 1, tile2L xm (.oddRepair 2) xp (.oddRepair 3)),
   (pos 2 y 1, tile2L xm (.oddRepair 3) zm (.oddRepair 4)),
   (pos 2 y 0, tile2L zp (.oddRepair 4) xp (.returnPath 0))]

def rawStorePieceL (p : Parity) (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTileL p b)] ++
    (if p = .odd then [(pos (-1) ys 0, startSecondTileL)] else []) ++
    [(pos x ys 1, bridgeStartTileL),
     (pos x ys 2, northCornerTileL)]
  let run := (List.finRange (northRunCount b w)).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTileL i.val)
  start ++ run ++ if p = .odd then oddTerminalL b w else evenTerminalL b w

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

def storeBridgeL (p : Parity) (w : Bool) : Position 3 × PhysicalTile 3 LL :=
  (pos (storeX p) (sourceStoreY w) 2, tile2L ym (.bridge 0 false) yp (.bridge 0 true))

def changedStoreTileL (p : Parity) (w : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    PhysicalTile 3 LL := fun e =>
  if q = pos (storeX p) (sourceStoreY w - 1) 2 ∧ e = yp then some (.bridge 0 false)
  else if q = pos (storeX p) (sourceStoreY w) 2 ∧ e = ym then some (.bridge 0 true)
  else t e

def nativeStorePieceL (p : Parity) (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  (rawStorePieceL p b w).flatMap fun m =>
    let translated := (northShift (sourceStoreY w) m.1, changedStoreTileL p w m.1 m.2)
    if m.1 = pos (storeX p) (sourceStoreY w) 2 then [storeBridgeL p w, translated]
    else [translated]

def returnTileL (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    PhysicalTile 3 LL := fun e =>
  if e = toward (returnPoint p w i) (predecessor p w i) then some (.returnPath i.val)
  else if e = toward (returnPoint p w i) (successor p w i) then
    some (if i.val + 1 < (returnPoints p w).length then .returnPath (i.val + 1) else .lo true 0)
  else none

def returnBridgeL (p : Parity) (w : Bool) : Position 3 × PhysicalTile 3 LL :=
  (pos (if p = .odd then 5 else 3) (sourceStoreY w) 3,
    tile2L yp (.bridge 1 false) ym (.bridge 1 true))

def changedReturnTileL (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    PhysicalTile 3 LL := fun e =>
  if crossesDown p w i ∧ e = ym then some (.bridge 1 false)
  else if crossesIn p w i ∧ e = yp then some (.bridge 1 true)
  else returnTileL p w i e

def nativeReturnPathL (p : Parity) (w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated := (northShift (sourceStoreY w) (pos q.1 q.2.1 q.2.2), changedReturnTileL p w i)
    if crossesDown p w i then [translated, returnBridgeL p w] else [translated]

def evenLoTailL : List (Position 3 × PhysicalTile 3 LL) :=
  [(pos 5 1 0, tile2L xm (.lo true 0) xp (.lo true 1)),
   (pos 6 1 0, tile2L xm (.lo true 1) xp (.lo true 2)),
   (pos 7 1 0, tile2L xm (.lo true 2) zp (.lo true 3))]

def oddLoTailL : List (Position 3 × PhysicalTile 3 LL) :=
  [(pos 7 1 0, tile2L xm (.lo true 0) zp (.lo true 3))]

def changedLoTileL (q : Position 3) (t : PhysicalTile 3 LL) : PhysicalTile 3 LL := fun e =>
  if q = pos 7 1 0 ∧ e = zp then none
  else if q = pos 7 1 0 ∧ e = xp then some (.guide .entrance)
  else t e

def loPieceL (p : Parity) : List (Position 3 × PhysicalTile 3 LL) :=
  (if p = .odd then oddLoTailL else evenLoTailL).map fun m => (m.1, changedLoTileL m.1 m.2)

def nativeReturnPieceL (p : Parity) (w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  nativeReturnPathL p w ++ loPieceL p

def nativeStationPieceL (p : Parity) (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  readerPieceL b ++ nativeStorePieceL p b w ++ nativeReturnPieceL p w

def guideTileL (i : Fin 63) : PhysicalTile 3 LL := fun e =>
  if e = toward (thisPoint i) (prevPoint i) then
    some (.guide (Tile.Construction.Passes.Lift.Lft1Guide.incoming i))
  else if e = toward (thisPoint i) (nextPoint i) then
    some (.guide (Tile.Construction.Passes.Lift.Lft1Guide.outgoing i))
  else none

def guidePieceL : List (Position 3 × PhysicalTile 3 LL) :=
  (List.finRange 63).map fun i =>
    let q := thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTileL i)

def forkTileL : PhysicalTile 3 LL := fun e =>
  if e = xm then some (.guide .fork)
  else if e = zp then some (.lo true 3)
  else if e = yp then some .reset
  else none

/-- **The unsheared LIFT_1 station with local labels**, shape `(p, b, w)`. -/
def stationPieceL (p : Parity) (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  nativeStationPieceL p b w ++ guidePieceL ++ [(pos 31 1 0, forkTileL)]

end Station

section Shear

/-- A local move. -/
abbrev MoveL := Position 3 × PhysicalTile 3 LL

def setFaceL (t : PhysicalTile 3 LL) (d : Direction 3) (g : Option LL) : PhysicalTile 3 LL :=
  fun e => if e = d then g else t e

def shiftedL (m : MoveL) : MoveL :=
  (pos (m.1 0) (m.1 1) (m.1 2 + if 13 ≤ m.1 1 then 7 else 0), m.2)

def crossesUpL (a b : MoveL) : Bool := decide (a.1 1 < 13 ∧ 13 ≤ b.1 1)

def crossesDownL (a b : MoveL) : Bool := decide (13 ≤ a.1 1 ∧ b.1 1 < 13)

def crossedGlueL (a : MoveL) (up : Bool) : LL := (a.2 (if up then yp else ym)).getD .missing

def bridgeTileL (crossed : LL) (up : Bool) (k : Fin 7) : PhysicalTile 3 LL :=
  let incoming := if up then (if k.val = 0 then ym else zm)
                  else (if k.val = 0 then yp else zp)
  let outgoing := if up then zp else zm
  fun d =>
    if d = incoming then some (.shear crossed k.val)
    else if d = outgoing then some (.shear crossed (k.val + 1))
    else none

def bridgeMovesL (a b : MoveL) (crossed : LL) (up : Bool) : List MoveL :=
  (List.finRange 7).map fun k =>
    (pos (b.1 0) (b.1 1) (a.1 2 + if up then (k.val : Int) else -(k.val : Int)),
      bridgeTileL crossed up k)

def beforeBridgeL (a : MoveL) (crossed : LL) (up : Bool) : MoveL :=
  (a.1, setFaceL a.2 (if up then yp else ym) (some (.shear crossed 0)))

def afterBridgeL (b : MoveL) (crossed : LL) (up : Bool) : MoveL :=
  (b.1, setFaceL (setFaceL b.2 (if up then ym else yp) none) (if up then zm else zp)
    (some (.shear crossed 7)))

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Shear.shearGo`. -/
def shearGoL (oldPrev shiftedPrev : MoveL) : List MoveL → List MoveL
  | [] => [shiftedPrev]
  | cur :: rest =>
      let next := shiftedL cur
      if crossesUpL oldPrev cur then
        let g := crossedGlueL oldPrev true
        beforeBridgeL shiftedPrev g true ::
          bridgeMovesL shiftedPrev next g true ++
          shearGoL cur (afterBridgeL next g true) rest
      else if crossesDownL oldPrev cur then
        let g := crossedGlueL oldPrev false
        beforeBridgeL shiftedPrev g false ::
          bridgeMovesL shiftedPrev next g false ++
          shearGoL cur (afterBridgeL next g false) rest
      else
        shiftedPrev :: shearGoL cur next rest

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Shear.shearMoves`. -/
def shearMovesL : List MoveL → List MoveL
  | [] => []
  | first :: rest => shearGoL first (shiftedL first) rest

variable (base : LL → String)

end Shear

/-- **The sheared local station** of shape `(p, b, w)`. -/
def stationL (p : Parity) (b w : Bool) : List MoveL := shearMovesL (stationPieceL p b w)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

/-- An annotated station entry: cell, local tile, receiving face. -/
structure Ent where
  c : Pt
  t : PhysicalTile 3 LL
  ind : Direction 3

/-- Integer coordinates of a lattice position. -/
def P3 (q : Position 3) : Pt := (q 0, q 1, q 2)

/-- The face of `a` looking at `b` (when adjacent). -/
def dirTo (a b : Pt) : Direction 3 := (dirs.find? fun d => mv a d = b).getD xp

/-- Annotate a move list behind the cell `pr`. -/
def annotate : Pt → List MoveL → List Ent
  | _, [] => []
  | pr, m :: rest => ⟨P3 m.1, m.2, dirTo (P3 m.1) pr⟩ :: annotate (P3 m.1) rest

/-- The parent fork cell of a station (the previous station's fork). -/
def parentC : Pt := (-1, 1, 0)

/-- The annotated sheared station of shape `(p, b, w)`. -/
def ents (p : Parity) (b w : Bool) : List Ent := annotate parentC (stationL p b w)

/-- The label an entry receives. -/
def inLab (en : Ent) : LL := (en.t en.ind).getD .missing

/-- Labels private to one transition (store, return, bridges, shear). -/
def isPriv : LL → Bool
  | .lo _ _ | .ln _ | .bi | .cp | .branch _ | .q _ | .d _ | .sa _ | .guide _ | .reset => false
  | _ => true

/-- Labels scoped by the current state (reader). -/
def isCur : LL → Bool
  | .lo false _ | .ln _ | .bi | .cp | .branch _ | .q _ | .d _ | .sa _ => true
  | _ => false

/-- Labels scoped by the next state (LO tail, guide, fork). -/
def isNxt : LL → Bool
  | .lo true _ | .guide _ | .reset => true
  | _ => false

/-- The receiving face of the guide ports. -/
def guideInDir : GuidePort → Direction 3
  | .entrance => xm
  | .edge i => toward (thisPoint ⟨i.val + 1, by omega⟩) (prevPoint ⟨i.val + 1, by omega⟩)
  | .fork => xm

/-- The receiving face of a state-scoped label (by formula). -/
def dirF : LL → Direction 3
  | .lo _ n => if n = 3 then zm else xm
  | .ln _ => xm
  | .bi => zp
  | .cp => xm
  | .branch b => if b then ym else yp
  | .q _ => xp
  | .d b => if b then ym else yp
  | .sa _ => xp
  | .guide g => guideInDir g
  | .reset => ym
  | _ => xp

/-- The entry of a station receiving a label. -/
def searchEnt (p : Parity) (b w : Bool) (l : LL) : Option Ent :=
  (ents p b w).find? fun en => inLab en == l

/-- The receiving face of a private label, by search. -/
def searchDir (p : Parity) (b w : Bool) (l : LL) : Direction 3 :=
  ((searchEnt p b w l).map Ent.ind).getD xp

/-- The LO tail tile `n` of parity `p`. -/
def loTileL (p : Parity) (n : ℕ) : Option (PhysicalTile 3 LL) :=
  ((loPieceL p)[n]?).map Prod.snd

/-- The receiving local tile of a state-scoped label, by formula: the
reader roles, the store start, the LO tail, the guide and the fork. -/
def recvF (p : Parity) : LL → Option (PhysicalTile 3 LL)
  | .lo _ n => if n = 3 then some (readerTileL false .lu) else loTileL p n
  | .ln e => if e.val = 0 then some (readerTileL false .ln) else some (readerTileL false .pb)
  | .bi => some (readerTileL false .bl)
  | .cp => some (readerTileL false .en)
  | .branch b => some (readerTileL b .branch)
  | .q b => some (readerTileL b .branchBack)
  | .d b => some (readerTileL b .branchLow)
  | .sa b => some (startTileL p b)
  | .guide .entrance => some (guideTileL 0)
  | .guide (.edge i) => some (guideTileL ⟨i.val + 1, by omega⟩)
  | .guide .fork => some forkTileL
  | _ => none

def tileEqB (t t' : PhysicalTile 3 LL) : Bool := dirs.all fun e => t e == t' e

/-- Every label of a tile satisfies `f`. -/
def allLab (f : LL → Bool) (t : PhysicalTile 3 LL) : Bool :=
  dirs.all fun e => match t e with
    | some l => f l
    | none => true

/-- The receiving label of an entry is admissible: its receiving face is not
blank, and it is private, or a state-scoped label received by its formula
tile on its formula face (the current-state lo label only at level 3, the
next-state ones below 3, the bit-carrying labels with the station's bit). -/
def inOK (p : Parity) (b : Bool) (en : Ent) : Bool :=
  let l := inLab en
  (en.t en.ind).isSome &&
  (isPriv l ||
    ((match l with
      | .lo nxt n => nxt == decide (n ≠ 3)
      | .branch b0 | .q b0 | .d b0 | .sa b0 => b0 == b
      | .reset => false
      | _ => true) &&
     en.ind == dirF l &&
     match recvF p l with
     | some t => tileEqB t en.t
     | none => false))

/-- Every face of an entry: blank, its receiving face, a private label
produced towards the next entry, or a state-scoped label produced against
its formula face. -/
def faceOK (en : Ent) (next : Option Ent) (e : Direction 3) : Bool :=
  match en.t e with
  | none => true
  | some l => e == en.ind ||
      (if isPriv l then
        match next with
        | some n => e == n.ind.opposite && l == inLab n
        | none => false
      else e == (dirF l).opposite)

/-- The read guard: the stored bit occupies the branch cell not taken. -/
def readGuardC (b : Bool) : Pt := if b then (2, 0, 0) else (2, 2, 0)

/-- The exit guard: at the last station the next LU cell, elsewhere the
reset tail's first cell. -/
def exitGuardC (final : Bool) : Pt := if final then (31, 1, 1) else (31, 2, 0)

/-- The exit cell: the reset tail's first cell at the last station, the next
LU elsewhere. -/
def exitCell (final : Bool) : Pt := if final then (31, 2, 0) else (31, 1, 1)

def exitDir (final : Bool) : Direction 3 := if final then yp else zp

def exitLab (final : Bool) : LL := if final then .reset else .lo true 3

/-- One route step: `en` produces `lab` on `out` towards `nextC`; every other
face looks at the predecessor (its receiving face), is blank, or looks at a
blocker. -/
def stepOK (Bl : List Pt) (pred : Pt) (en : Ent) (out : Direction 3) (nextC : Pt)
    (lab : LL) : Bool :=
  mv en.c out == nextC && en.t out == some lab && out != en.ind &&
    dirs.all fun e => e == out || (e == en.ind && mv en.c e == pred) ||
      (e != en.ind && (en.t e).isNone) || Bl.contains (mv en.c e)

/-- **The station check**, one pass: admissible receiving labels, the face
grammar, and the route steps against the blockers (the read guard and the
exit guard of the given finality); the last entry (the fork) steps to the
exit. -/
def stationCk (p : Parity) (b final : Bool) : Pt → List Ent → Bool
  | _, [] => true
  | pred, [en] =>
      inOK p b en && dirs.all (faceOK en none) &&
        stepOK [readGuardC b, exitGuardC final] pred en (exitDir final) (exitCell final)
          (exitLab final)
  | pred, en :: en' :: rest =>
      inOK p b en && dirs.all (faceOK en (some en')) &&
        stepOK [readGuardC b, exitGuardC final] pred en en'.ind.opposite en'.c (inLab en') &&
        stationCk p b final en.c (en' :: rest)

/-- The private receiving labels of a station. -/
def privLabs (l : List Ent) : List LL := (l.map inLab).filter isPriv

/-- First and last entries: the LU at `(-1,1,1)` and the fork at `(31,1,0)`. -/
def endsOK (p : Parity) (b w : Bool) : Bool :=
  (match (ents p b w).head? with
    | some en => en.c == (-1, 1, 1) && tileEqB en.t (readerTileL false .lu)
    | none => false) &&
  (match (ents p b w).getLast? with
    | some en => en.c == (31, 1, 0)
    | none => false)

/-- Slab bounds for the separation of consecutive stations: every cell has
`-1 ≤ x ≤ 31`; cells at `x = -1` are low (`y ≥ 10` or `z ≤ 2`, not the parent
cell); cells at `x = 31` are high (the fork cell, or `z ≥ 6` with `y ≤ 9`). -/
def slabOK (p : Parity) (b w : Bool) : Bool :=
  (ents p b w).all fun en =>
    decide (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) &&
    (en.c.1 != -1 || (decide (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) && en.c != parentC)) &&
    (en.c.1 != 31 || (en.c == (31, 1, 0) || decide (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9)))

/-- Distinct cells, off the guards and the parent cell. -/
def cellsOK (p : Parity) (b w : Bool) : Bool :=
  decide ((ents p b w).map Ent.c).Nodup &&
    ((ents p b w).all fun en =>
      en.c != readGuardC b && en.c != (31, 1, 1) && en.c != (31, 2, 0) && en.c != parentC)

/-- The face grammar of an entry, as a proposition over the station `L`. -/
def FaceF (L : List Ent) (en : Ent) (e : Direction 3) : Prop :=
  en.t e = none ∨ e = en.ind ∨
    ∃ l, en.t e = some l ∧
      ((isPriv l = true ∧ ∃ n ∈ L, e = n.ind.opposite ∧ l = inLab n) ∨
        (isPriv l = false ∧ e = (dirF l).opposite))

/-- Global semantic labels of the LIFT_1 stations. -/
inductive GLab
  | rdr (p : Parity) (x : State) (l : LL)
  | prv (p : Parity) (s : State) (b : Bool) (l : LL)
  deriving DecidableEq

/-- Tag a local label in the context `(p, s, b)` with successor state `q`. -/
def tag' (p : Parity) (s : State) (b : Bool) (q : State) : LL → GLab
  | .lo nxt n => .rdr p (if nxt then q else s) (.lo false n)
  | .ln e => .rdr p s (.ln e)
  | .bi => .rdr p s .bi
  | .cp => .rdr p s .cp
  | .branch b' => .rdr p s (.branch b')
  | .q b' => .rdr p s (.q b')
  | .d b' => .rdr p s (.d b')
  | .sa b' => .rdr p s (.sa b')
  | .guide g => .rdr p q (.guide g)
  | .reset => .rdr p q .reset
  | l => .prv p s b l

/-- Tag a local label in the context `(p, s, b)`. -/
def tag (p : Parity) (s : State) (b : Bool) : LL → GLab := tag' p s b (step s b)

/-- The tag used for the receiver of a state-scoped label. -/
def tagFor (p : Parity) (x : State) : LL → LL → GLab
  | .branch b0 => tag p x b0
  | .q b0 => tag p x b0
  | .d b0 => tag p x b0
  | .sa b0 => tag p x b0
  | .lo _ n => if n = 3 then tag p x false else tag' p x false x
  | .ln _ => tag p x false
  | .bi => tag p x false
  | .cp => tag p x false
  | _ => tag' p x false x

/-- The stand-in for the keyed route's first tile (the reset tail), on the
next state `x`: only its receiving face. -/
def t0Tile (p : Parity) (x : State) : PhysicalTile 3 GLab :=
  fun e => if e = ym then some (.rdr p x .reset) else none

/-- **The receiver of a global label**: for a private label the entry of the
transition's station receiving it, for a state-scoped label its formula
tile, for the reset label the route stand-in. -/
def recvTile : GLab → Option (PhysicalTile 3 GLab)
  | .rdr p x .reset => some (t0Tile p x)
  | .rdr p x l => (recvF p l).map (relabel (tagFor p x l))
  | .prv p s b l => (searchEnt p b (written s b) l).map fun en => relabel (tag p s b) en.t

/-- The receiving face of a global label. -/
def dirG : GLab → Direction 3
  | .rdr _ _ l => dirF l
  | .prv p s b l => searchDir p b (written s b) l

/-- The tiles of the station of context `c`. -/
def ctxTiles (c : Parity × State × Bool) : List (PhysicalTile 3 GLab) :=
  (ents c.1 c.2.2 (written c.2.1 c.2.2)).map fun en => relabel (tag c.1 c.2.1 c.2.2) en.t

/-- **The reference stock**: every station tile of every context `(p, s, b)`,
and the route stand-in of every state with a productive final key. -/
def stockG : Finset (PhysicalTile 3 GLab) :=
  (Finset.univ : Finset (Parity × State × Bool)).biUnion (fun c => (ctxTiles c).toFinset) ∪
    ((Finset.univ : Finset (Parity × State)).filter
      fun px => (Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey px.2).isSome).image
      fun px => t0Tile px.1 px.2

attribute [local irreducible] stockG

/-- Unit-strength glue on the global labels. -/
def refPhG : GluePhysics GLab := ⟨fun _ => 1⟩

/-- The seed state has a productive final key (closed fact, checked by the kernel). -/
theorem t0_live : (Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
    (⟨0, by decide⟩ : State)).isSome = true := by decide +kernel

/-- **The per-shape check**: the station check for both finalities, distinct
private labels, distinct cells off the guards, the end entries, the slab. -/
def shapeOK (p : Parity) (b w : Bool) : Bool :=
  stationCk p b false parentC (ents p b w) && stationCk p b true parentC (ents p b w) &&
    decide (privLabs (ents p b w)).Nodup && cellsOK p b w && endsOK p b w && slabOK p b w

/-- **The facts of one shape**, read from the per-shape checks. -/
structure ShapeFacts (p : Parity) (b w : Bool) : Prop where
  ck : ∀ final, stationCk p b final parentC (ents p b w) = true
  nodup : (privLabs (ents p b w)).Nodup
  cells : ((ents p b w).map Ent.c).Nodup
  off : ∀ en ∈ ents p b w,
    en.c ≠ readGuardC b ∧ en.c ≠ (31, 1, 1) ∧ en.c ≠ (31, 2, 0) ∧ en.c ≠ parentC
  head : ∃ en, (ents p b w).head? = some en ∧ en.c = (-1, 1, 1) ∧ en.t = readerTileL false .lu
  last : ∃ en, (ents p b w).getLast? = some en ∧ en.c = (31, 1, 0)
  slab : ∀ en ∈ ents p b w, (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) ∧
    (en.c.1 = -1 → (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) ∧ en.c ≠ parentC) ∧
    (en.c.1 = 31 → en.c = (31, 1, 0) ∨ (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9))

/-- All eight shapes checked. -/
def AllShapes : Prop := ∀ (p : Parity) (b w : Bool), ShapeFacts p b w

end Tile.Construction.Passes.Lift.Lift1J


