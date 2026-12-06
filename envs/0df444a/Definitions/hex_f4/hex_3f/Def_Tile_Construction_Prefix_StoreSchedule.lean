-- Prove2me | Definitions.hex_f4.hex_3f.Def_Tile_Construction_Prefix_StoreSchedule
-- name    : Tile_Construction_Prefix_StoreSchedule
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:25:42.199252+00:00
-- url     : https://prove2.me/theorems/f43fbf02-2b08-4d50-9d06-34dc22595ed0
-- title:
--   Tile.Construction.Prefix.StoreSchedule
-- statement:
--   Source reader/store handoff. This consumes the SA fibre of the actual.
--
--   Definition layer of module `Tile.Construction.Prefix.StoreSchedule` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StoreSchedule.lean

import Definitions.hex_43.hex_22.Def_Tile_Construction_Prefix_SealReceivers_grp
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

namespace Tile.Construction.Prefix.StoreSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.ResetReceivers

/-- At the store handoff, all seven preceding reader cells are occupied. -/
def entryOccupied (b final : Bool) : Finset (Position 3) :=
  insert (readerPos b .branchBack)
    (Tile.Construction.Prefix.ReaderSchedule.occupied b final .back)

set_option backward.isDefEq.respectTransparency false in
inductive InitialEdge where
  | start | second | bridge
  deriving DecidableEq, Fintype

def initialSource : InitialEdge → StoreInitialRole
  | .start => .start | .second => .second | .bridge => .bridgeStart

def initialTarget : InitialEdge → StoreInitialRole
  | .start => .second | .second => .bridgeStart | .bridge => .northCorner

def initialOut : InitialEdge → Direction 3
  | .start => xm | .second | .bridge => zp

def initialOrdinal : InitialEdge → Nat
  | .start => 0 | .second => 1 | .bridge => 2

def initialRoles : List StoreInitialRole := [.start,.second,.bridgeStart,.northCorner]

def initialPos (b : Bool) : StoreInitialRole → Position 3
  | .start => pos 0 (sourceStartY b) 0
  | .second => pos (-1) (sourceStartY b) 0
  | .bridgeStart => pos (-1) (sourceStartY b) 1
  | .northCorner => pos (-1) (sourceStartY b) 2

def initialOccupied (b final : Bool) (k : InitialEdge) : Finset (Position 3) :=
  ((initialRoles.take (initialOrdinal k)).map (initialPos b)).foldl
    (fun acc p => insert p acc)
    (insert (readerPos b .branchLow) (entryOccupied b final))

def northPos (b : Bool) (j : Nat) : Position 3 :=
  pos (storeX true) (sourceStartY b+1+(j : Int)) 2

def northBaseOccupied (b final : Bool) : Finset (Position 3) :=
  initialRoles.foldl (fun occupied k => insert (initialPos b k) occupied)
    (insert (readerPos b .branchLow) (entryOccupied b final))

def northOccupied (b final : Bool) (j : Nat) : Finset (Position 3) :=
  northBaseOccupied b final ∪ (Finset.range j).image (northPos b)

def cornerOccupied (b final : Bool) : Finset (Position 3) :=
  insert (initialPos b .bridgeStart) (initialOccupied b final .bridge)

def terminalPos (w : Bool) : StoreTerminalRole → Position 3
  | .topDrop => pos (-1) (sourceStoreY w+1) 2
  | .lowerTurn => pos (-1) (sourceStoreY w+1) 1
  | .eastZero => pos 0 (sourceStoreY w+1) 1
  | .eastOne => pos 1 (sourceStoreY w+1) 1
  | .eastDrop => pos 2 (sourceStoreY w+1) 1
  | .returnPort => pos 2 (sourceStoreY w+1) 0

def terminalRoles : List StoreTerminalRole :=
  [.topDrop,.lowerTurn,.eastZero,.eastOne,.eastDrop,.returnPort]

def terminalSource : TerminalBodyRole → StoreTerminalRole
  | .lowerTurn => .topDrop | .eastZero => .lowerTurn | .eastOne => .eastZero
  | .eastDrop => .eastOne | .returnPort => .eastDrop

def terminalOut : TerminalBodyRole → Direction 3
  | .lowerTurn | .returnPort => zm
  | .eastZero | .eastOne | .eastDrop => xp

def terminalBaseOccupied (b final w : Bool) : Finset (Position 3) :=
  insert (pos (storeX true) (sourceStoreY w) 2)
    (northOccupied b final (northRunCount b w))

def terminalOccupied (b final w : Bool) (k : TerminalBodyRole) : Finset (Position 3) :=
  ((terminalRoles.take (terminalBodyIndex k)).foldl
    (fun occupied r => insert (terminalPos w r) occupied) (terminalBaseOccupied b final w))

end Tile.Construction.Prefix.StoreSchedule


