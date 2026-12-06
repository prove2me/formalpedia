-- Prove2me | Definitions.hex_e1.hex_01.Def_Tile_Construction_Prefix_DoubleScheduleCore
-- name    : Tile_Construction_Prefix_DoubleScheduleCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:17:58.035221+00:00
-- url     : https://prove2.me/theorems/e101326d-1ace-486d-841d-07f460f6ee69
-- title:
--   Prefix double-source schedule
-- statement:
--   Defines the store prefix and the positions, cells, and successive occupied sets of the double-source schedule.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixeTypedFamily.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStitchRoles.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailRouteChainReceiver.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/DoubleComposition.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStitchContact.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenTailReceivers.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/DoubleSchedule.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationContact.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixeTypedOwned.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b8.hex_f2.Def_Tile_Construction_Prefix_StoreExit
import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Init.Control.StateRef
import Init.Data.Ord.UInt
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.ST
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.TreeMap.Basic

-- source: Tile.Construction.Prefix.DoubleComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.DoubleRoute

/-- Exact store source prefix before its native returnPort endpoint. -/
def storePrefix (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  initialRoles.map (initialCell s b) ++
    (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
    [bridgeCell s b] ++ (terminalRoles.take 5).map (terminalCell s b)

end Tile.Construction.Prefix.DoubleComposition



end

-- source: Tile.Construction.Prefix.DoubleSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.StoreSchedule Tile.Construction.Prefix.StoreRoute

/-- Original doublePiece position, indexed by its source role. -/
def doublePos (w : Bool) (i : Fin 30) : Position 3 :=
  let q := doublePoint (sourceStoreY w+1) i
  pos q.1 q.2.1 q.2.2

/-- The exact move appearing in the source's Fin30 map. -/
def doubleCell (s : State) (b : Bool) (i : Fin 30) : Position 3 × PhysicalTile 3 Label :=
  (doublePos (step s b).1 i,doubleTile true s b i)

/-- The store endpoint has been placed when the first double cell moves. -/
def doubleBase (b final w : Bool) : Finset (Position 3) :=
  insert (terminalPos w .returnPort) (exitOccupied b final w)

/-- Exactly the earlier double source roles augment the store prefix. -/
def doubleOccupied (b final w : Bool) (n : Nat) : Finset (Position 3) :=
  doubleBase b final w ∪
    (Finset.univ.filter (fun i : Fin 30 => i.val<n)).image (doublePos w)

end Tile.Construction.Prefix.DoubleSchedule



end


