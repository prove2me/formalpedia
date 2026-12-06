-- Prove2me | Definitions.hex_cf.hex_7f.Def_Tile_Construction_Chain_Registration
-- name    : Tile_Construction_Chain_Registration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:45:41.264817+00:00
-- url     : https://prove2.me/theorems/cf7f62ef-7747-53b9-b7be-b8ec2123108b
-- title:
--   Tile.Construction.Chain.Registration
-- statement:
--   SourceRegistration: births whose raw parent is a non-terminal CHAIN role.
--
--   Definition layer of module `Tile.Construction.Chain.Registration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Registration.lean

import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp

set_option autoImplicit false

namespace Tile.Construction.Chain.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Unit-strength source system over the CHAIN stock with its PROBE exit tile; it is used only
to read the static receiver facts out of the CHAIN route certificate. -/
def zeroSystem : System 3 String where
  glue := ⟨fun _ => 1⟩
  tileSet := chainExitStock
  seed := System.SingletonRoot.raw 0 exitTileT
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = 0
    · subst p
      rw [System.SingletonRoot.raw_root] at ht
      exact Option.some.inj ht ▸ Finset.mem_insert_self _ _
    · rw [System.SingletonRoot.raw_of_ne exitTileT hp] at ht
      cases ht
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Chain.Registration


