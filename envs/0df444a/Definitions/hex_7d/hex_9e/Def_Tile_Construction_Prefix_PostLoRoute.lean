-- Prove2me | Definitions.hex_7d.hex_9e.Def_Tile_Construction_Prefix_PostLoRoute
-- name    : Tile_Construction_Prefix_PostLoRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:52:57.395829+00:00
-- url     : https://prove2.me/theorems/7d9e0b25-8782-4cbf-aecf-c8e0a4fc0e67
-- title:
--   Tile.Construction.Prefix.PostLoRoute
-- statement:
--   Actual odd post-LO seams.
--
--   Definition layer of module `Tile.Construction.Prefix.PostLoRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PostLoRoute.lean

import Definitions.hex_e1.hex_01.Def_Tile_Construction_Prefix_DoubleScheduleCore
import Definitions.hex_70.hex_ae.Def_Tile_Construction_Prefix_ReturnOrder

set_option autoImplicit false

namespace Tile.Construction.Prefix.PostLoRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.ReturnPath

/-- Final patched guide role, with its original source position. -/
def guideCell (s : State) (b : Bool) (i : Fin 63) :
    Position 3 × PhysicalTile 3 Label :=
  (let q := thisPoint i; pos q.1 q.2.1 q.2.2,patchedGuideRoleTile ((s,b),i))

/-- Actual marker role, installed only at tail stations by the source. -/
def markerCell (s : State) (b : Bool) (i : Fin 90) :
    Position 3 × PhysicalTile 3 Label :=
  (let q := markerPoint i; pos q.1 q.2.1 q.2.2,markerTile true (step s b).2 i)

/-- Actual BACKWRITE role; its source labels are independent of station state. -/
def backwriteCell (i : Fin 534) : Position 3 × PhysicalTile 3 Label :=
  (let q := Tile.Construction.Prefix.Backwrite.backwritePoint i; pos q.1 q.2.1 q.2.2,
    Tile.Construction.Prefix.Backwrite.backwriteTile i)

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

/-- Only the two downward LO entrance namespaces; wrappers never create one. -/
def detourKey : Label → Option Bool
  | .markIn true _ => some false
  | .markEdge true _ _ => some false
  | .backwriteIn => some true
  | .backwriteEdge _ => some true
  | _ => none

def NoDetour (t : PhysicalTile 3 Label) : Prop := ∀ d,(t d).bind detourKey=none

open Tile.Construction.Prefix.DoubleSchedule Tile.Construction.Prefix.ReturnOrder

/-- Occupancy immediately before the patched LO endpoint moves: the exact
store prefix, optional double prefix, and all preceding native-return cells. -/
def postLoOccupied (b final w tail : Bool) : Finset (Position 3) :=
  occupied (if tail then doubleOccupied b final w 30 else doubleBase b final w)
    w (Count w-1)

open Tile.Construction.Prefix.PathGeometry

/-- The two labels accepted by the repaired first guide, excluding internal edges. -/
def guideEntryKey : Label → Option Bool
  | .guide true _ .entrance => some false
  | .backwriteResume => some true
  | _ => none

def NoGuideEntry (t : PhysicalTile 3 Label) : Prop :=
  ∀ d,(t d).bind guideEntryKey=none

open Tile.Construction.Prefix.DoubleComposition

/-- The next actual source cell after patched LO, in source patch priority. -/
def postLoNext (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  if hasTail s then markerCell s b 0 else if isTrigger s b then backwriteCell 0 else guideCell s b 0

end Tile.Construction.Prefix.PostLoRoute


