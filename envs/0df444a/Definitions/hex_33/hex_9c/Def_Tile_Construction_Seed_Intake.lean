-- Prove2me | Definitions.hex_33.hex_9c.Def_Tile_Construction_Seed_Intake
-- name    : Tile_Construction_Seed_Intake
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:05:32.484026+00:00
-- url     : https://prove2.me/theorems/339c8474-ccb1-5acf-82f3-2c929d66c1ee
-- title:
--   Tile.Construction.Seed.Intake
-- statement:
--   M4 §2.2: the native seed is vacant on every intake site (`SeedIntake`).
--
--   Definition layer of module `Tile.Construction.Seed.Intake` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Intake.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source

set_option autoImplicit false

namespace Tile.Construction.Seed.Intake

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY incoming sideStep)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Seed.LaneVacant (ResCell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The context's lane is served by an emitted branch of the native seed. -/
def Fed (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) : Prop :=
  (incoming c.receiver c.side).1 = (nativeSeedInput code hseed).origin ∧
    (nativeSeedInput code hseed).mask hcode (Tile.Construction.Seed.MacroSeedLane.sideIdx
        (opp c.side)) = true

/-- The literal word of the branch serving the context's lane. -/
def fedWord (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) : List Bool :=
  (nativeSeedInput code hseed).words hcode (Tile.Construction.Seed.MacroSeedLane.sideIdx
      (opp c.side))

end

end Tile.Construction.Seed.Intake


