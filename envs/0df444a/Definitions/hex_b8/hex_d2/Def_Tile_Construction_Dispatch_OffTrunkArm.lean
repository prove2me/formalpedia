-- Prove2me | Definitions.hex_b8.hex_d2.Def_Tile_Construction_Dispatch_OffTrunkArm
-- name    : Tile_Construction_Dispatch_OffTrunkArm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:46:10.146998+00:00
-- url     : https://prove2.me/theorems/b8d216bc-d998-5f63-a303-b914bd88174b
-- title:
--   Tile.Construction.Dispatch.OffTrunkArm
-- statement:
--   Off-trunk FAN cells miss the outgoing arm (AMB-PB, paper P17 FAN/arm part).
--
--   Definition layer of module `Tile.Construction.Dispatch.OffTrunkArm` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/OffTrunkArm.lean

import Definitions.hex_25.hex_ea.Def_Tile_Construction_Tower_PredSeams_grp

set_option autoImplicit false

namespace Tile.Construction.Dispatch.OffTrunkArm

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData NativeFrame StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Out

open Tile.Construction.Passes.Out.BtermLiftJ

end Out

/-- The FAN-local region of an off-trunk cell toward `bay`. -/
def FanLocal (bay : Fin 3) (v : Position 3) : Prop :=
  -3 ≤ v 0 ∧ v 0 ≤ 1 ∧ 18 ≤ v 1 ∧ v 1 ≤ 25 ∧
    (v 2 + 2 ≤ Tile.Construction.Passes.Fan.Core.bayZ bay ∨
        Tile.Construction.Passes.Fan.Core.bayZ bay + 19 ≤ v 2)

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- The cell box of an off-trunk cell in the OUT pass frame. -/
def FanBox (w : Tile.Construction.Model.Scale.Pt) : Prop := -3 ≤ w.1 ∧ w.1 ≤ 1 ∧ 1 ≤ w.2.1 ∧ w.2.1 ≤
    8

end

end Tile.Construction.Dispatch.OffTrunkArm


