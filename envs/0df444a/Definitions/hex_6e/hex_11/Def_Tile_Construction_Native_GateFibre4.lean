-- Prove2me | Definitions.hex_6e.hex_11.Def_Tile_Construction_Native_GateFibre4
-- name    : Tile_Construction_Native_GateFibre4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:45:35.980628+00:00
-- url     : https://prove2.me/theorems/6e11e645-eec9-55c2-a7c3-ffce65753a23
-- title:
--   Tile.Construction.Native.GateFibre4
-- statement:
--   The selected-slot laws `SelLaws` on the even-pinned arguments.
--
--   Definition layer of module `Tile.Construction.Native.GateFibre4` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/GateFibre4.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_de.hex_11.Def_Tile_Construction_Return_RetNativeJ
import Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp
import Definitions.hex_eb.hex_07.Def_Tile_Construction_Return_CdNativeJ
import Definitions.hex_b0.hex_bd.Def_Tile_Construction_Family_FamNativeSelected2Even
import Definitions.hex_cd.hex_76.Def_Tile_Construction_Seed_MacroSeedLane

open Tile.Construction.Return.CdNativeJ (gateTile cellsK cdOff headC perC tailC persC)

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Native.GateFibre4

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Return.RetNativeJ (rotD refRet retRows)

open Tile.Construction.Labels.CDprime (Port sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (P Pt)

section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

section Gate

/-- **Carried inventory fact, one per side**: the installed fibre of the side gate's launch on
`-z` is the even render of the header LU of the even table of the installed side. -/
def GateLaunchSide (s : Fin 4) : Prop :=
  r5Inventory.fibre Tile.Construction.Labels.CDprime.zm
      (some
          (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2)
        (Tile.Construction.Frames.FrozenBgate.bfLaunch
            (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2)))) =
    {Tile.Construction.Native.SelectClassifier.renderSelect
        (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + s)) false
      ((Tile.Construction.Family.FamNativeSelected2.evenTable
          (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + s))).base.data.luTile
        (Tile.Construction.Family.FamNativeSelected2.evenTable
            (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + s))).selS)}

end Gate

section Apart

open Tile.Construction.Return.WinnerReturnForced (walk cellsWA cellsWB binCells bPCells bstopCells addCell aAnchor bAnchor famB)

open Tile.Construction.Return.Generated (cellPos cprimeIn)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp gX gY)

open Tile.Construction.Intake.Lane (laneCell lanePt)

end Apart

section Recv

open Tile.Construction.Return.Generated (inventoryTileAt)

/-- The C′/D′ roles' tiles. -/
def CdDom (u : PhysicalTile 3 Port) : Prop := ∃ r, u = sourceFaces r

/-- **Carried spelling fact (C′/D′)** for the spelling `f` of side `s`. -/
def CdSpellRel (s : Fin 4) (f : PhysicalTile 3 Port → PhysicalTile 3 String) : Prop :=
  Tile.Construction.Native.RotatedRef.FaceRel Tile.Construction.Return.CdNativeJ.refSys f (rotD 2 s)
      CdDom

/-- **Carried ownership fact (C′/D′)**. -/
def CdOwned (s : Fin 4) (f : PhysicalTile 3 Port → PhysicalTile 3 String) : Prop :=
  ∀ r e, ∀ x ∈ Tile.Construction.Platform.TileNumbering.installedInventory.stock,
      x (rotD 2 s e).opposite = f (sourceFaces r) (rotD 2 s e) →
    (f (sourceFaces r) (rotD 2 s e)).isSome → ∃ t ∈
        Tile.Construction.Return.CdNativeJ.refSys.tileSet, f t = x

end Recv

end

end Tile.Construction.Native.GateFibre4

end


