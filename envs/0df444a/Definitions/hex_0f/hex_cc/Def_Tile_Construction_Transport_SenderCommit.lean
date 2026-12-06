-- Prove2me | Definitions.hex_0f.hex_cc.Def_Tile_Construction_Transport_SenderCommit
-- name    : Tile_Construction_Transport_SenderCommit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:30:28.755346+00:00
-- url     : https://prove2.me/theorems/0fcc32d9-d616-42ed-b123-69641bf2d62b
-- title:
--   Tile.Construction.Transport.SenderCommit
-- statement:
--   The sender's Commit from its actual SELECT TAKE, with raw-ancestor provenance.
--
--   Definition layer of module `Tile.Construction.Transport.SenderCommit` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/SenderCommit.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_dd.hex_5e.Def_Tile_Construction_Transport_WitnessTransport
import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **Backed cells**: every cell of the witness is a native seed cell or is placed by a raw
ancestor of `o` (reflexive: `o` itself may be a cell). -/
def Backed (raw : RawSkeleton history) (o : history.NonseedOccurrence) {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed finish block target) : Prop :=
  ∀ cell ∈ w.cells,
    (simulator code hcode hseed).seed (cellPos block cell) ≠ none ∨
    ∃ a : history.NonseedOccurrence,
      (history.placement a).position = cellPos block cell ∧ Anc raw a o

end

end Tile.Construction.Transport.SenderCommit


