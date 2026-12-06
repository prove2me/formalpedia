-- Prove2me | Definitions.hex_54.hex_1f.Def_Tile_Construction_FrameZero_ApexSeamCatalogProduction
-- name    : Tile_Construction_FrameZero_ApexSeamCatalogProduction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-24T21:20:47.188129+00:00
-- url     : https://prove2.me/theorems/541fca84-eadb-4fd8-83ea-c69ec3d9f3ff
-- title:
--   Tile.Construction.FrameZero.ApexSeamCatalogProduction
-- statement:
--   P5 production repair, slice S2: the production instance.
--
--   Definition layer of module `Tile.Construction.FrameZero.ApexSeamCatalogProduction` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definition `r5InventorySeam` (the production inventory), copied verbatim. The two lemmas of the module, `oldFork_mem_r5Inventory` and `mem_r5InventorySeam_stock_iff`, are published as theorem nodes.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ApexSeamCatalogProduction.lean

import Definitions.hex_b5.hex_df.Def_Tile_Construction_FrameZero_ApexSeamCatalog
import Definitions.hex_79.hex_a0.Def_Tile_Construction_Labels_PartialCatalog

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

/-- **The repaired production inventory.** -/
def r5InventorySeam : Tile.Construction.Family.Inventory String :=
  mapInventory seamRepairAll Tile.Construction.Labels.Inventory.r5Inventory

end Tile.Construction.FrameZero.ApexSeamRepair


