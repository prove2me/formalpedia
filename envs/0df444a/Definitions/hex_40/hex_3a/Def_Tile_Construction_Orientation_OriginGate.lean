-- Prove2me | Definitions.hex_40.hex_3a.Def_Tile_Construction_Orientation_OriginGate
-- name    : Tile_Construction_Orientation_OriginGate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:27:40.243424+00:00
-- url     : https://prove2.me/theorems/403a6899-d8aa-576a-980c-1776a8085dcc
-- title:
--   Tile.Construction.Orientation.OriginGate
-- statement:
--   The original tagged ORIGIN gate and its exact odd H.sel receiver.
--
--   Definition layer of module `Tile.Construction.Orientation.OriginGate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/OriginGate.lean

import Definitions.hex_85.hex_26.Def_Tile_Construction_Orientation_Origin

set_option autoImplicit false

namespace Tile.Construction.Orientation.OriginGate

open Tile.ATAM Tile.Geometry Tile.Checker Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Row Slot Label PTile Data Mode Kind evalSel)

open Tile.Construction.Family.SelectKeyedRoute (xm xp ym yp zm zp)

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

abbrev tile (j : Fin 4) := Tile.Construction.Family.OriginE.gateTile j

abbrev input (j : Fin 4) := Tile.Construction.Orientation.Origin.gateIn j

/-- The original source H.sel state, without enumerating rows or states. -/
def numeric (side : Fin 4) : PTile := (Tile.Construction.Family.Select.oddData side).luTile 3

def label (side : Fin 4) : String := Tile.Construction.Frames.Frozen.label
    (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
  (spell side (true,(5,[3])))

def child (side : Fin 4) : PhysicalTile 3 String :=renderSelect side true (numeric side)

end Tile.Construction.Orientation.OriginGate


