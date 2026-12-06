-- Prove2me | Definitions.hex_9e.hex_a6.Def_Tile_Construction_Intake_PreEntryScript
-- name    : Tile_Construction_Intake_PreEntryScript
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:14:05.768656+00:00
-- url     : https://prove2.me/theorems/9ea6e3f4-9cb4-5705-86f9-19d06dc6c322
-- title:
--   Tile.Construction.Intake.PreEntryScript
-- statement:
--   The prescribed claim, RET, CD and SELECT-entry script.
--
--   Definition layer of module `Tile.Construction.Intake.PreEntryScript` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/PreEntryScript.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source

set_option autoImplicit false

namespace Tile.Construction.Intake.PreEntryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- A reference route edge records only its adjacent cells and equal facing labels. -/
def Shared {L : Type*} (a b : PhysicalMove 3 L) : Prop :=
  ∃ e : Direction 3, Position.translate e.step b.1 = a.1 ∧
    ∃ l : L, b.2 e = some l ∧ a.2 e.opposite = some l

def retExit (c : ReceiverContext code) : PhysicalMove 3 String :=
  ((c.retFrame hcode hseed).ρ
      (Tile.Construction.Return.Generated.cellPos Tile.Construction.Return.Generated.cprimeIn.cell),
    Tile.Construction.Return.RetResidue.fS 2 c.side
      (Tile.Construction.Return.Generated.inventoryTileAt
          Tile.Construction.Return.Generated.cprimeIn.row))

def cdFirst (c : ReceiverContext code) : PhysicalMove 3 String :=
  Tile.Construction.Return.CdNativeJ.mapM (c.cdPlace hcode hseed)
      (Tile.Construction.Native.BoardS.nativeCd c.side)
    (Tile.Construction.Return.CdNativeJ.toMove (Tile.Construction.Return.CdNativeJ.sh c.cdWidth)
      (((-3, -4, -2) : Tile.Construction.Passes.Out.BtermLiftJ.Pt), .role (.c 0)))

def cdGate (c : ReceiverContext code) : PhysicalMove 3 String :=
  (c.cdPlace hcode hseed (Tile.Checker.TreeStock.pos (-1) 1 0),
    Tile.Construction.Frames.FrozenBgateSides.key c.side 2)

end

end Tile.Construction.Intake.PreEntryScript


