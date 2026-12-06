-- Prove2me | Definitions.hex_e7.hex_d1.Def_Tile_Construction_Orientation_RaceRet
-- name    : Tile_Construction_Orientation_RaceRet
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:43:43.447735+00:00
-- url     : https://prove2.me/theorems/e7d1bf5a-35d6-5d8a-a0d6-39824bfb44cf
-- title:
--   Tile.Construction.Orientation.RaceRet
-- statement:
--   Orientation cone, RACE55 serial roles and the repaired RET rows.
--
--   Definition layer of module `Tile.Construction.Orientation.RaceRet` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/RaceRet.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f8.hex_ca.Def_Tile_Construction_Return_RetContact
import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock

set_option autoImplicit false

namespace Tile.Construction.Orientation.RaceRet

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Race.Race55Source (Role nativeTile aIn sIn)

open Tile.Construction.Return.Generated (inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Race.Labels (raceTile theta)

open Tile.Construction.Return.RetContact (predOf)

open Tile.Construction.Return.RetLabels (stripped tag)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

/-- Byte `7` of a label name is present and is not `n`. -/
def byte7OK (x : String) : Bool :=
  match x.toList[7]? with
  | some c => c != 'n'
  | none => false

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

attribute [local irreducible] Tile.Construction.Return.RetContact.retCheck

/-- A RACE55 serial role (not the fork). -/
def Serial (r : Role) : Prop := ∀ p, r ≠ .fork p

/-- The input face of a RACE55 serial role, before the frame. -/
def din : Role → Direction 3
  | .fork _ => Tile.Construction.Race.Race55Source.zm
  | .apex _ k => aIn k
  | .claim => Tile.Construction.Race.Race55Source.ym
  | .start k => sIn k
  | .ain0 => Tile.Construction.Race.Race55Source.xp

/-- The block sources. -/
inductive Src where
  | race (j s : Fin 4) (r : Role) (hr : Serial r) (hmem : raceTile j s r ∈ starInventory.stock)
  | ret (j s : Fin 4) (i : ℕ) (p : Direction 3) (hp : predOf i = some p)
      (hmem : fN j s (inventoryTileAt i) ∈ starInventory.stock)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .race j s r _ _ => raceTile j s r
  | .ret j s i _ _ _ => fN j s (inventoryTileAt i)

/-- The designated input face of a source. -/
def input : Src → Direction 3
  | .race j s r _ _ => theta j s (din r)
  | .ret j s _ p _ _ => rotD j s p

/-- The child outside the block: the side gate of side `s`, outer frame `j`, on its input. -/
def GateChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ j s : Fin 4, u = Tile.Construction.Frames.FrozenBgateSides.key s j ∧ e.opposite =
      Tile.Construction.Frames.FrozenBgateSides.inputDir s j

/-- The `ConeLaw` clause of one source, with the side-gate child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ GateChild u e

end Tile.Construction.Orientation.RaceRet


