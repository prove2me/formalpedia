-- Prove2me | Definitions.hex_16.hex_2e.Def_Tile_Construction_Orientation_Probe
-- name    : Tile_Construction_Orientation_Probe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T14:45:06.759995+00:00
-- url     : https://prove2.me/theorems/162eb21b-7aae-5d0c-a301-5d5e6535236b
-- title:
--   Tile.Construction.Orientation.Probe
-- statement:
--   Orientation cone, PROBE block: the source roles and their cone cases.
--
--   Definition layer of module `Tile.Construction.Orientation.Probe` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Probe.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp

set_option autoImplicit false

namespace Tile.Construction.Orientation.Probe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell)

open Tile.Construction.Probe.StationFaces (TS inF)

open Tile.Construction.Probe.ResetFaces (rIn)

open Tile.Construction.Probe.Receivers (stile rtile)

open Tile.Construction.Probe.Contact (StationChild ResetChild TerminalPort)

open Tile.Construction.Prefix.ProbeResetLN (Role)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The PROBE sources: installed station roles and retained non-guard reset roles. -/
inductive Src where
  | station (j : Fin 4) (a : PhysicalTile 3 Label) (ha : a ∈ TS)
  | reset (j : Fin 4) (r : Role) (hk : Tile.Construction.FrameZero.Probe.keepReset r = true)
      (hg : r ≠ .guard)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .station j a _ => stile j a
  | .reset j r _ _ => rtile j r

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .station j a _ => turn j (inF a)
  | .reset j r _ _ => turn j (rIn r)

/-- The `ConeLaw` clause of one source. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

end Tile.Construction.Orientation.Probe


