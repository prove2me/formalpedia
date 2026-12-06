-- Prove2me | Definitions.hex_64.hex_5c.Def_Tile_Construction_Orientation_KeyedChildren
-- name    : Tile_Construction_Orientation_KeyedChildren
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:54:10.560796+00:00
-- url     : https://prove2.me/theorems/645c133d-af0d-5f15-aa35-aacaf8dae767
-- title:
--   Tile.Construction.Orientation.KeyedChildren
-- statement:
--   Orientation cone, keyed returns: the launch children resolved.
--
--   Definition layer of module `Tile.Construction.Orientation.KeyedChildren` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/KeyedChildren.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d5.hex_52.Def_Tile_Construction_Orientation_Keyed
import Definitions.hex_32.hex_7f.Def_Tile_Construction_Orientation_Fup

set_option autoImplicit false

namespace Tile.Construction.Orientation.KeyedChildren

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Key Port Role Index sourceFaces)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort pred)

open Tile.Construction.Labels.SelExhaustion (σk)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Orientation.Keyed (Src tileRaw input)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- A FUP child: the FUP source receiving the `fup` launch. -/
def FupChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ s' : Tile.Construction.Orientation.Fup.Src, Tile.Construction.Orientation.Fup.tileRaw s' = u ∧
    e.opposite = Tile.Construction.Orientation.Fup.input s'

/-- An even SELECT child: the even station receiving an odd ALIGN/PACE launch. -/
def EvenChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (k : Fin 4) (o : Tile.Construction.Orientation.SelectOccurrence.EvenOccurrence k),
    u = o.tile ∧ e.opposite = o.pred

/-- The remaining launch children: the even ALIGN/PACE launches and the `bterm` launches. -/
def LaunchChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (k : Fin 4) (parity : Bool) (key : Key),
    (key = .bterm ∨ (parity = false ∧ (key = .align ∨ key = .pace))) ∧
    u e.opposite = some (Tile.Construction.Orientation.SelectKeyedClassifier.queryLabel k parity
        key .launch)

/-- The `ConeLaw` clause of one source, with the launch children. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
        FupChild u e ∨ EvenChild u e ∨ LaunchChild u e

end Tile.Construction.Orientation.KeyedChildren


