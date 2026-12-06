-- Prove2me | Definitions.hex_49.hex_c6.Def_Tile_Construction_Orientation_Fan
-- name    : Tile_Construction_Orientation_Fan
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:16:18.595858+00:00
-- url     : https://prove2.me/theorems/49c64ec0-2897-450f-8762-772f7114362b
-- title:
--   Tile.Construction.Orientation.Fan
-- statement:
--   Orientation cone, FAN: the installed FAN family of every side.
--
--   Definition layer of module `Tile.Construction.Orientation.Fan` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Fan.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
import Definitions.hex_2e.hex_0b.Def_Tile_Construction_Passes_Fan_Orientation
import Definitions.hex_54.hex_49.Def_Tile_Construction_Platform_ExecutableScale_grp

set_option autoImplicit false

namespace Tile.Construction.Orientation.Fan

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Labels.Inventory

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Fan.SpellWord (fanTok bfTok)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

/-- The physical FAN tile of a typed tile at side `s`. -/
def fanTile (s : Fin 4) (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame s)
      (GlueLift.liftTile (Tile.Construction.Passes.Fan.String.labelName s) t)

/-- The two BF-token labels. -/
def isBF : Label → Bool
  | .bfLaunch _ => true
  | .bfReaderStart _ => true
  | _ => false

/-- The block sources: FAN-owned typed tiles of every side, with their U* membership. -/
inductive Src where
  | fan (s : Fin 4) (t : PhysicalTile 3 Label) (ht : t ∈
      Tile.Construction.Passes.Fan.String.ownFamily.stock)
      (hmem : fanTile s t ∈ starInventory.stock)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .fan s t _ _ => fanTile s t

/-- The designated input face of a source: the typed input, turned by the frame. -/
noncomputable def input : Src → Direction 3
  | .fan s t _ _ => turnJ (Tile.Construction.Passes.Fan.String.outerFrame s)
                      (Tile.Construction.Passes.Fan.Orientation.input t)

/-- The child outside the block: a tile receiving the framed BF launch of a FAN gate. -/
def BFChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (s : Fin 4) (q : Parity), u e.opposite =
    some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s)
        (Tile.Construction.Passes.Fan.String.labelName s (.bfLaunch q)))

/-- The `ConeLaw` clause of one source, with the BF child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ BFChild u e

end Tile.Construction.Orientation.Fan


