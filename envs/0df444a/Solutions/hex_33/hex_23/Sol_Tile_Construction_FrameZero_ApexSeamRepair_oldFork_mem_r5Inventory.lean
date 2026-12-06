-- Prove2me | solution 1 for Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_r5Inventory
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:26:56.953103+00:00
-- url     : https://prove2.me/submissions/250cd652-6a33-403b-82ea-4a5361830468

import Definitions.hex_54.hex_1f.Def_Tile_Construction_FrameZero_ApexSeamCatalogProduction
import Theorems.hex_f5.hex_a1.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_framed_base

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

set_option backward.isDefEq.respectTransparency false in
theorem oldFork_mem_r5Inventory_proof (j : Fin 4) (p : Bool) :
    oldFork j p ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  rw [Tile.Construction.Family.Inventory.mem_stock]
  refine ⟨Tile.Construction.Labels.Inventory.Fam.z10b j, ?_⟩
  change oldFork j p ∈ (Tile.Construction.Labels.Inventory.z10bFamily j).stock
  exact oldFork_mem_framed_base j p

end Tile.Construction.FrameZero.ApexSeamRepair

section
open Tile in
open Tile.Construction in
open Tile.Construction.FrameZero in
open Tile.Construction.FrameZero.ApexSeamRepair in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign in
theorem solution :
    ∀ (j : Fin 4) (p : Bool),
    oldFork j p ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
  @Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_r5Inventory_proof
end
