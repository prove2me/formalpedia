-- Prove2me | Definitions.hex_6f.hex_fb.Def_Tile_Construction_Prefix_StockProbe
-- name    : Tile_Construction_Prefix_StockProbe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:45:17.341374+00:00
-- url     : https://prove2.me/theorems/6ffb8b3b-8a81-4273-9772-7b2bec2e385d
-- title:
--   Tile.Construction.Prefix.StockProbe
-- statement:
--   The PROBE6 station rows of the stock, by rule, and their owner law.
--
--   Definition layer of module `Tile.Construction.Prefix.StockProbe` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StockProbe.lean

import Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
import Definitions.hex_ed.hex_a1.Def_Tile_Construction_Prefix_Decrement_grp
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

namespace Tile.Construction.Prefix.StockProbe

open Tile.Construction.Prefix.StockStates (wcode wdec)

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStore

open Tile.Construction.Prefix.ProbeStationShift Tile.Construction.Prefix.ProbeStation

abbrev PState := Tile.Construction.Prefix.ProbeState.State

/-- Constructor kind of a countdown state. -/
def kindCode : PState → Nat
  | .head => 0 | .bad => 1 | .start _ => 2 | .digits0 _ => 3
  | .digits1 b _ => 4 + (if b then 1 else 0) | .ending b _ => 6 + (if b then 1 else 0)
  | .done b => 8 + (if b then 1 else 0)

def word : PState → Word
  | .head => [] | .bad => [] | .start p => p.1 | .digits0 p => p.1
  | .digits1 _ p => p.1 | .ending _ p => p.1 | .done _ => []

/-- Build a prefix-carrying countdown state from its word. -/
def mkQ (words : Finset Word) (w : Word) (k : Prefix words → PState) : Option PState :=
  if h : w ∈ prefixes words then some (k ⟨w, h⟩) else none

def mk (k : Nat) (w : Word) : Option PState :=
  if k = 0 then some .head else if k = 1 then some .bad
  else if k = 2 then mkQ startWords w .start
  else if k = 3 then mkQ bitWords w .digits0
  else if k = 4 then mkQ bitOrZeroSeparator w (.digits1 false)
  else if k = 5 then mkQ bitOrZeroSeparator w (.digits1 true)
  else if k = 6 then mkQ endWords w (.ending false)
  else if k = 7 then mkQ endWords w (.ending true)
  else if k = 8 then some (.done false) else if k = 9 then some (.done true) else none

def encP (s : PState) : Nat := kindCode s * 63 + wcode (word s)

def decP (n : Nat) : Option PState :=
  match mk (n / 63) (wdec 5 (n % 63)) with
  | some s => if encP s = n then some s else none
  | none => none

/-- All countdown states. -/
def allStates : List PState := (List.range (10 * 63)).filterMap decP

/-- A PROBE6 station row. -/
inductive Row where
  | pre (p : Bool) (s : PState) (r : Fin 5)
  | branch (p : Bool) (s : PState) (b : Bool) (r : Fin 3)
  | store (p : Bool) (s : PState) (b : Bool) (i : Nat)
  | storeBridge (p : Bool) (s : PState) (b : Bool)
  | ret (p : Bool) (s : PState) (b : Bool) (i : Nat)
  | retBridge (p : Bool) (s : PState) (b : Bool)
  | lo (p : Bool) (t : PState) (k : Fin 3)
  | guide (p : Bool) (t : PState) (i : Fin 63)
  | fork (p : Bool) (t : PState)
  deriving DecidableEq

def preRole (r : Fin 5) : ReaderRole :=
  if r.val = 0 then .lu else if r.val = 1 then .ln else if r.val = 2 then .pb
  else if r.val = 3 then .bl else .en

def branchRole (r : Fin 3) : ReaderRole :=
  if r.val = 0 then .branch else if r.val = 1 then .branchBack else .branchLow

def blank : PhysicalTile 3 Label := fun _ => none

def storeTile (p : Bool) (s : PState) (b : Bool) (i : Nat) : PhysicalTile 3 Label :=
  match (rawStorePiece p s b)[i]? with
  | some (q, t) => shiftedStoreTile p s b q t
  | none => blank

def retTile (p : Bool) (s : PState) (b : Bool) (i : Nat) : PhysicalTile 3 Label :=
  if h : i < (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p (step s b).1).length then
    shiftedReturnTile p s b ⟨i, h⟩
  else blank

/-- LO tail tile `k` of the successor `t` (odd: one tile; even: three), with the station's guide
junction on the tile at `pos 7 1 0` (`nativeLoTile`). -/
def loTile (p : Bool) (t : PState) (k : Fin 3) : PhysicalTile 3 Label := fun e =>
  if p || k.val = 2 then
    (if e = zp then none else if e = xp then some (.guide p t .entrance)
     else if e = xm then some (.north (.lo p t (if p then 0 else 2))) else none)
  else if e = xm then some (.north (.lo p t k.val))
  else if e = xp then some (.north (.lo p t (k.val + 1))) else none

def forkTileOf (p : Bool) (t : PState) : PhysicalTile 3 Label := fun e =>
  if e = xm then some (.guide p t .fork)
  else if e = zp then some (.north (.lo p t 3))
  else if e = yp then some (.resetStart p (resetKey t))
  else none

/-- **The tile of a row.** -/
def tile : Row → PhysicalTile 3 Label
  | .pre p s r => rawTile p s false (preRole r)
  | .branch p s b r => rawTile p s b (branchRole r)
  | .store p s b i => storeTile p s b i
  | .storeBridge p s b => (storeBridge p s b).2
  | .ret p s b i => retTile p s b i
  | .retBridge p s b => (returnBridge p s b).2
  | .lo p t k => loTile p t k
  | .guide p t i => Tile.Construction.Prefix.ProbeGuide.guideTile p t i
  | .fork p t => forkTileOf p t

def storeLen (p : Bool) (s : PState) (b : Bool) : Nat := (rawStorePiece p s b).length

def retLen (p : Bool) (s : PState) (b : Bool) : Nat :=
  (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p (step s b).1).length

def transitions : List (Bool × PState × Bool) :=
  [false, true].flatMap fun p => allStates.flatMap fun s => [(p, s, false), (p, s, true)]

def preds (p : Bool) (t : PState) : List (PState × Bool) :=
  (transitions.filter fun x => x.1 == p && (step x.2.1 x.2.2).2 == t).map Prod.snd

def storeRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  .storeBridge p s b :: (List.range (storeLen p s b)).map (.store p s b)

def retRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  .retBridge p s b :: (List.range (retLen p s b)).map (.ret p s b)

/-- The rows carrying the store bridge labels: the bridge tile and the store tiles at the two cells
around the cut (`shiftedStoreTile`). -/
def storeBridgeRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  .storeBridge p s b :: (List.range (storeLen p s b)).filterMap fun i =>
    match (rawStorePiece p s b)[i]? with
    | some (q, _) =>
      if q = pos (storeX p) (sourceStoreY (step s b).1 - 1) 2 ∨
          q = pos (storeX p) (sourceStoreY (step s b).1) 2 then some (.store p s b i) else none
    | none => none

/-- The rows carrying the return bridge labels: the bridge tile and the return tiles that cross the
cut. -/
def retBridgeRows (p : Bool) (s : PState) (b : Bool) : List Row :=
  .retBridge p s b :: (List.range (retLen p s b)).filterMap fun i =>
    if h : i < (Tile.Construction.Prefix.ProbeNativeReturn.returnPoints p (step s b).1).length then
      if crossesDown p (step s b).1 ⟨i, h⟩ || crossesIn p (step s b).1 ⟨i, h⟩ then
          some (.ret p s b i)
      else none
    else none

def candNorth : NorthPort → List Row
  | .lo p t _ => (List.finRange 5).map (.pre p t) ++ [.fork p t] ++
                  (List.finRange 3).map (.lo p t) ++
      (preds p t).map fun sb => .ret p sb.1 sb.2 (retLen p sb.1 sb.2 - 1)
  | .ln p s _ => (List.finRange 5).map (.pre p s)
  | .bi p s => (List.finRange 5).map (.pre p s)
  | .cp p s => (List.finRange 5).map (.pre p s)
  | .branch p s b => (List.finRange 5).map (.pre p s) ++ (List.finRange 3).map (.branch p s b)
  | .q p s b => (List.finRange 3).map (.branch p s b)
  | .d p s b => (List.finRange 3).map (.branch p s b)
  | .sa p s b => (List.finRange 3).map (.branch p s b) ++ [.store p s b 0]
  | .store tr _ => (List.range 4).map (.store tr.parity tr.current tr.readBit)
  | .northPath tr n =>
      let st := if tr.parity then 4 else 3
      [.store tr.parity tr.current tr.readBit (st - 1 + n), .store tr.parity tr.current tr.readBit
          (st + n)]
  | .evenJog tr _ => storeRows tr.parity tr.current tr.readBit
  | .evenDrop tr _ => storeRows tr.parity tr.current tr.readBit
  | .oddRepair tr _ => storeRows tr.parity tr.current tr.readBit
  | .returnPath tr n =>
      [.store tr.parity tr.current tr.readBit (storeLen tr.parity tr.current tr.readBit - 1),
       .ret tr.parity tr.current tr.readBit n, .ret tr.parity tr.current tr.readBit (n - 1)]
  | .bridge tr k _ =>
      if k.val = 0 then storeBridgeRows tr.parity tr.current tr.readBit
      else retBridgeRows tr.parity tr.current tr.readBit

def candGuide (p : Bool) (t : PState) : GuidePort → List Row
  | .entrance => (List.finRange 3).map (.lo p t) ++ [.guide p t 0]
  | .edge i => [.guide p t ⟨i.val, by omega⟩, .guide p t ⟨i.val + 1, by omega⟩]
  | .fork => [.guide p t 62, .fork p t]

def keyState : ResetKey → PState
  | .continueKey => .done false
  | .terminalKey => .done true
  | .dormant s => s

def cand : Label → List Row
  | .north port => candNorth port
  | .guide p t port => candGuide p t port
  | .resetStart p key => [.fork p (keyState key)]

def candNorthCore : NorthPort → List Row
  | .lo p t _ => (List.finRange 5).map (.pre p t) ++ [.fork p t] ++ (List.finRange 3).map (.lo p t)
  | port => candNorth port

def predsNorth : NorthPort → List Row
  | .lo p t _ => (preds p t).map fun sb => .ret p sb.1 sb.2 (retLen p sb.1 sb.2 - 1)
  | _ => []

def candCore : Label → List Row
  | .north port => candNorthCore port
  | l => cand l

def predsPart : Label → List Row
  | .north port => predsNorth port
  | _ => []

end Tile.Construction.Prefix.StockProbe


