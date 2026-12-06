-- Prove2me | Definitions.hex_66.hex_05.Def_Tile_Construction_Select_ReturnRegistration
-- name    : Tile_Construction_Select_ReturnRegistration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:10:57.030793+00:00
-- url     : https://prove2.me/theorems/6605cf08-8cf5-5ff7-ac38-b6d75ad6309b
-- title:
--   Tile.Construction.Select.ReturnRegistration
-- statement:
--   SourceRegistration: births whose raw parent is a SELECT extra or keyed-return cell.
--
--   Definition layer of module `Tile.Construction.Select.ReturnRegistration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/ReturnRegistration.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin columnOrigin EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The next role of the same exit in the same list. -/
def nextRole (R : SelectReturnRole) (h : R.index.val + 1 < R.moves.length) : SelectReturnRole :=
  { R with index := ⟨R.index.val + 1, h⟩ }

/-- The first body role after the extra. -/
def bodyRole (R : SelectReturnRole) (h : 0 < R.exit.returnMoves.length) : SelectReturnRole :=
  { R with extra := false, index := ⟨0, h⟩ }

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Select.ReturnRegistration


