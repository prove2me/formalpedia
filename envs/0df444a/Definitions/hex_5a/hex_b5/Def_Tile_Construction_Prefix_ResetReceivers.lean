-- Prove2me | Definitions.hex_5a.hex_b5.Def_Tile_Construction_Prefix_ResetReceivers
-- name    : Tile_Construction_Prefix_ResetReceivers
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:46:02.268834+00:00
-- url     : https://prove2.me/theorems/5ab5cb67-a8ec-448c-aa74-e47c4bd1718c
-- title:
--   Tile.Construction.Prefix.ResetReceivers
-- statement:
--   Odd Q6SER reset-entry exclusions.
--
--   Definition layer of module `Tile.Construction.Prefix.ResetReceivers` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ResetReceivers.lean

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

namespace Tile.Construction.Prefix.ResetReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label GuidePort)

open Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.WorkingReset (resetEntry headTile)

open Tile.Construction.Prefix.Return (ym)

abbrev GuideRole := (Tile.Construction.Prefix.State.State × Bool) × Fin 63

/-- The source guide role after the station's exact entrance repair. -/
def patchedGuideRoleTile (r : GuideRole) : PhysicalTile 3 Label :=
  let q := Tile.Construction.Prefix.Guide.thisPoint r.2
  Tile.Construction.Prefix.Station.firstGuideTile true r.1.1 r.1.2
    (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2)
    (Tile.Construction.Prefix.Guide.guideTile true
      (Tile.Construction.Prefix.Transition.step r.1.1 r.1.2).2 r.2)

/-- The actual odd singleton LO tile after its source position shift and
station patch, with no replacement of the source conditionals. -/
def oddLoRoleTile (sb : Tile.Construction.Prefix.State.State × Bool) : PhysicalTile 3 Label :=
  let next := (Tile.Construction.Prefix.Transition.step sb.1 sb.2).2
  let y := Tile.Construction.Prefix.Store.sourceStoreY
      (Tile.Construction.Prefix.Transition.step sb.1 sb.2).1
  Tile.Construction.Prefix.Station.nativeLoTile true sb.1 sb.2
    (Tile.Construction.Prefix.StationShift.northShift y (Tile.Checker.TreeStock.pos 7 1 0))
    (Tile.Construction.Prefix.Store.tile2 Tile.Checker.TreeStock.xm (.north (.lo true next 0))
      Tile.Checker.TreeStock.zp (.north (.lo true next 3)))

abbrev ReturnPathRole := (sb : Tile.Construction.Prefix.State.State × Bool) ×
  Fin (Tile.Construction.Prefix.NativeReturn.returnPoints true
    (Tile.Construction.Prefix.Transition.step sb.1 sb.2).1).length

abbrev ReturnBridgeRole := { r : ReturnPathRole //
  Tile.Construction.Prefix.StationShift.crossesDown true
    (Tile.Construction.Prefix.Transition.step r.1.1 r.1.2).1 r.2 = true }

abbrev ShiftedReturnRole := ReturnPathRole ⊕ ReturnBridgeRole

def returnRoleInput : ShiftedReturnRole → Tile.Construction.Prefix.State.State × Bool
  | .inl r => r.1
  | .inr r => r.val.1

/-- Exact translated-path or conditionally inserted bridge source cell. -/
def shiftedReturnRoleCell : ShiftedReturnRole → Position 3 × PhysicalTile 3 Label
  | .inl r =>
      let w := (Tile.Construction.Prefix.Transition.step r.1.1 r.1.2).1
      let q := Tile.Construction.Prefix.NativeReturn.returnPoint true w r.2
      (Tile.Construction.Prefix.StationShift.northShift (Tile.Construction.Prefix.Store.sourceStoreY
          w)
        (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2),
       Tile.Construction.Prefix.StationShift.shiftedReturnTile true r.1.1 r.1.2 r.2)
  | .inr r => Tile.Construction.Prefix.StationShift.returnBridge true r.val.1.1 r.val.1.2

/-- The source role after its actual tail return patch. -/
def shiftedReturnRoleTile (r : ShiftedReturnRole) : PhysicalTile 3 Label :=
  Tile.Construction.Prefix.Station.nativeReturnTile true (returnRoleInput r).1 (returnRoleInput r).2
    (shiftedReturnRoleCell r).1 (shiftedReturnRoleCell r).2

set_option backward.isDefEq.respectTransparency false in
inductive StoreInitialRole where
  | start | second | bridgeStart | northCorner
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive StoreTerminalRole where
  | topDrop | lowerTurn | eastZero | eastOne | eastDrop | returnPort
  deriving DecidableEq, Fintype

def storeTerminalIndex : StoreTerminalRole → Fin 6
  | .topDrop => 0 | .lowerTurn => 1 | .eastZero => 2
  | .eastOne => 3 | .eastDrop => 4 | .returnPort => 5

abbrev StoreAtom (sb : Tile.Construction.Prefix.State.State × Bool) := StoreInitialRole ⊕
  (Fin (Tile.Construction.Prefix.Store.northRunCount sb.2
    (Tile.Construction.Prefix.Transition.step sb.1 sb.2).1) ⊕ StoreTerminalRole)

abbrev StorePathRole := (sb : Tile.Construction.Prefix.State.State × Bool) × StoreAtom sb

/-- The four source initial cells, retaining their original constructors. -/
def storeInitialCell (sb : Tile.Construction.Prefix.State.State × Bool) :
    StoreInitialRole → Position 3 × PhysicalTile 3 Label
  | .start => (Tile.Checker.TreeStock.pos 0 (Tile.Construction.Prefix.Store.sourceStartY sb.2) 0,
      Tile.Construction.Prefix.Store.startTile true sb.1 sb.2)
  | .second => (Tile.Checker.TreeStock.pos (-1) (Tile.Construction.Prefix.Store.sourceStartY sb.2)
                  0,
      Tile.Construction.Prefix.Store.startSecondTile true sb.1 sb.2)
  | .bridgeStart => (Tile.Checker.TreeStock.pos (Tile.Construction.Prefix.Store.storeX true)
      (Tile.Construction.Prefix.Store.sourceStartY sb.2) 1,
          Tile.Construction.Prefix.Store.bridgeStartTile true sb.1 sb.2)
  | .northCorner => (Tile.Checker.TreeStock.pos (Tile.Construction.Prefix.Store.storeX true)
      (Tile.Construction.Prefix.Store.sourceStartY sb.2) 2,
          Tile.Construction.Prefix.Store.northCornerTile true sb.1 sb.2)

/-- A terminal role selects one of the six source terminal constructors. -/
def storeTerminalCell (sb : Tile.Construction.Prefix.State.State × Bool) (r : StoreTerminalRole) :
    Position 3 × PhysicalTile 3 Label :=
  (Tile.Construction.Prefix.Store.oddTerminal true sb.1 sb.2)[(storeTerminalIndex r).val]'(by
    simpa [Tile.Construction.Prefix.Store.oddTerminal] using (storeTerminalIndex r).isLt)

/-- The raw source store cell selected by its semantic constructor. -/
def rawStoreRoleCell (r : StorePathRole) : Position 3 × PhysicalTile 3 Label :=
  match r.2 with
  | .inl a => storeInitialCell r.1 a
  | .inr (.inl i) =>
      (Tile.Checker.TreeStock.pos (Tile.Construction.Prefix.Store.storeX true)
        (Tile.Construction.Prefix.Store.sourceStartY r.1.2 + 1 + (i.val : Int)) 2,
       Tile.Construction.Prefix.Store.northRunTile true r.1.1 r.1.2 i)
  | .inr (.inr a) => storeTerminalCell r.1 a

abbrev StoreBridgeRole := { r : StorePathRole //
  (rawStoreRoleCell r).1 = Tile.Checker.TreeStock.pos (Tile.Construction.Prefix.Store.storeX true)
    (Tile.Construction.Prefix.Store.sourceStoreY (Tile.Construction.Prefix.Transition.step r.1.1
        r.1.2).1) 2 }

abbrev ShiftedStoreRole := StorePathRole ⊕ StoreBridgeRole

def storeRoleInput : ShiftedStoreRole → Tile.Construction.Prefix.State.State × Bool
  | .inl r => r.1
  | .inr r => r.val.1

/-- The exact shifted cell or source-enabled store bridge. -/
def shiftedStoreRoleCell : ShiftedStoreRole → Position 3 × PhysicalTile 3 Label
  | .inl r =>
      let y := Tile.Construction.Prefix.Store.sourceStoreY
          (Tile.Construction.Prefix.Transition.step r.1.1 r.1.2).1
      (Tile.Construction.Prefix.StationShift.northShift y (rawStoreRoleCell r).1,
       Tile.Construction.Prefix.StationShift.shiftedStoreTile true r.1.1 r.1.2
         (rawStoreRoleCell r).1 (rawStoreRoleCell r).2)
  | .inr r => Tile.Construction.Prefix.StationShift.storeBridge true r.val.1.1 r.val.1.2

end Tile.Construction.Prefix.ResetReceivers


