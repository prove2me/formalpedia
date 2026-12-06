-- Prove2me | Definitions.hex_c3.hex_1b.Def_Tile_Construction_Orientation_Tdm
-- name    : Tile_Construction_Orientation_Tdm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:05:51.881034+00:00
-- url     : https://prove2.me/theorems/c31b99eb-dc1b-515e-8999-c4337c01dda1
-- title:
--   Tile.Construction.Orientation.Tdm
-- statement:
--   Orientation cone: the entire installed TDM component.
--
--   Definition layer of module `Tile.Construction.Orientation.Tdm` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Tdm.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The TDM sources. The two raw `_ ∈ starInventory.stock` fields make every theorem
whose type mentions a partially applied constructor `Src.station … hen` or
`Src.route … hen` expensive for Lean 4.33's `LibrarySuggestions.SymbolFrequency`
module export: it folds the type of every indexed theorem, computes `getFunInfo` of
such partial applications and so `whnf`s the remaining field type, which overflows
the default `maxRecDepth` while the `.olean` is written (the same finding as
`EnOk`/`StarOk` in `Tile.Construction.Orientation.Trv`). The constructor-equation lemmas
(`injEq`, `inj`, `sizeOf_spec`) are unused and are therefore not generated; the
constructor types are unchanged. -/
inductive Src where
  | station (f : Fin 4) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
      (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
          Tile.Construction.Passes.Tdn.StructJ.entsN p b)
      (hmem :
          Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j
          mu p b en) ∈
        starInventory.stock)
  | route (f : Fin 4) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
      (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈
          Tile.Construction.Passes.Tdm.RouteRegistration.actualE)
      (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j
          mu p en) ∈
        starInventory.stock)

def tileRaw : Src → PhysicalTile 3 String
  | .station f j mu p b en _ _ =>
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu
          p b en)
  | .route f j mu p en _ _ =>
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p
          en)

def input : Src → Direction 3
  | .station f _ _ _ _ en _ _ => Tile.Construction.Travel.TrvStationOrient.rot f en.ind
  | .route f _ _ _ en _ _ => Tile.Construction.Travel.TrvStationOrient.rot f en.ind

/-- The exact first DELAY tile, with its actual receiving face. -/
def DelayChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (f : Fin 4) (mu : Tile.Construction.Passes.Delay.Control.Mode)
      (p : Tile.Construction.Passes.Delay.Control.Parity),
    u = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile mu p
          Tile.Construction.Passes.Delay.Control.initial) ∧
    e.opposite = zm

/-- The exact first TDN tile. The pinned TDM component does not use this alternative. -/
def TdnChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (f : Fin 4) (p : Bool),
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3
        0 p) ∧
    e.opposite = zm

def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      DelayChild u e ∨ TdnChild u e

namespace StationOwner

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

abbrev heads := Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.heads

abbrev Ns (s : String) : Prop := HeadIn heads s

def Away (l : String) : Prop := ∃ p rest, Sep p heads ∧ l = p ++ rest

end StationOwner

end Tile.Construction.Orientation.Tdm


