-- Prove2me | solution 1 for Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC_input
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T02:53:59.326088+00:00
-- url     : https://prove2.me/submissions/654f90fc-c653-4b0e-943d-aa1e74493328

import Definitions.hex_37.hex_14.Def_Tile_Construction_Seed_ClosureZLabels_grp
import Definitions.hex_a1.hex_47.Def_Tile_Construction_Platform_Platform_grp
import Definitions.hex_12.hex_c6.Def_Tile_Construction_Seed_AllCodeSeedStockCentre
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Platform.TileNumbering
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.TileNumbering

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory

/-- Membership in the installed platform records the physical six-key replacement. -/
theorem mem_platform_iff (tile : R5Tile) :
    tile ∈ platform.tileSet ↔
      (tile ∈ r5Inventory.stock ∧ ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
          tile) ∨
        ∃ j p, j ≠ 2 ∧ tile = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p := by
  change tile ∈ installedInventory.stock ↔ _
  exact Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff tile

/-- An old installed tile survives when it is not one of the deleted keys. -/
theorem mem_platform_of_mem_old_stock (tile : R5Tile)
    (hstock : tile ∈ r5Inventory.stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 tile) :
    tile ∈ platform.tileSet :=
  (mem_platform_iff tile).2 (Or.inl ⟨hstock, hkeep⟩)

end Tile.Construction.Platform.TileNumbering



end

end

-- source: Tile.Construction.Seed.ApexSeamSeedPreservation
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ApexSeamSeedPreservation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Every normalized raw SEED constructor avoids the terminal input. The kernel checks the
closed statement once over the 655 raw indices, the four frames and both parities. -/
theorem rawSeed_guide_ne (i : Tile.Construction.Family.Seed.rawFamily.Index)
    (j : Fin 4) (p : Bool) :
    GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.rawFamily.gen i) (guideFace j) ≠
      oldFork j p (guideFace j) := by
  revert i j p
  decide +kernel

/-- The four additional native TDN roots also have no terminal PROBE guide
input. This checks the actual root constructors, including both odd roots. -/
theorem nativeRoot_guide_ne (i : Tile.Construction.Family.SeedFrozenRoots.tdnRoots.Index)
    (j : Fin 4) (p : Bool) :
    Tile.Construction.Family.SeedFrozenRoots.tdnRoots.gen i (guideFace j) ≠
        oldFork j p (guideFace j) := by
  fin_cases j <;> cases p <;> revert i <;> decide +kernel

/-- Every tile of the actual native SEED family differs from every terminal
fork on that fork's guide input face. The membership proof is decomposed into
source constructors; the full physical inventory is not evaluated. -/
theorem seed_guide_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock) (j : Fin 4) (p : Bool) :
    t (guideFace j) ≠ oldFork j p (guideFace j) := by
  rw [Tile.Construction.Family.SeedFrozenRoots.seedFamily,
      Tile.Construction.Family.Family.stock_union] at ht
  rcases Finset.mem_union.mp ht with hbase | hroot
  · rw [Tile.Construction.Family.Seed.seedFamily_eq, Tile.Construction.Family.Family.stock_map]
      at hbase
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hbase
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact rawSeed_guide_ne i j p
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hroot
    exact nativeRoot_guide_ne i j p

/-- No native SEED tile is one of the six deleted physical keys. This is a
uniform stock fact; it has no target-code, mask, origin or reachability premise. -/
theorem seed_not_delete6 (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock) : ¬ Delete6 t := by
  rintro ⟨s, p, _, he⟩
  exact seed_guide_ne t ht (s + 2) p (congrFun he (guideFace (s + 2)))

end Tile.Construction.Seed.ApexSeamSeedPreservation



end

-- source: Tile.Construction.Seed.AllCodeSeedStockCentre
section

set_option autoImplicit false

namespace Tile.Construction.Seed.AllCodeSeedStockCentre

open Tile.ATAM Tile.Geometry

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- Exact conversion from original-catalog generator witnesses to the repaired
centre-stock argument consumed by codeDataOfSeed. Source seed preservation
discharges the replacement side condition; both stocks remain abstract. -/
theorem hstockC_input_proof (mask : Fin 4 → Bool) :
    (∀ t ∈ centreTiles mask,
      mapTile (runtimeLabel ∘ sideLabel 0) t ∈
          Tile.Construction.Platform.TileNumbering.platform.tileSet) ↔
    (∀ t ∈ centreTiles mask, ∃ f, ∃ i : (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).Index,
      (Tile.Construction.Labels.Inventory.r5Inventory.family f).gen i =
        mapTile (runtimeLabel ∘ sideLabel 0) t) := by
  constructor
  · intro _ t ht
    exact hstockC mask t ht
  · intro h t ht
    exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _
      (Tile.Construction.Family.Inventory.mem_stock_iff_gen.mpr (h t ht))
      (Tile.Construction.Seed.ApexSeamSeedPreservation.seed_not_delete6 _
          (centre_seed_stock mask t ht))

end Tile.Construction.Seed.AllCodeSeedStockCentre



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Seed in
open Tile.Construction.Seed.AllCodeSeedStockCentre in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Seed.MacroSeedValid in
open Tile.Construction.Seed.MacroSeedGlue in
open Tile.Construction.Seed.Inventory in
theorem solution :
    ∀ (mask : Fin 4 → Bool),
    (∀ t ∈ centreTiles mask,
      mapTile (runtimeLabel ∘ sideLabel 0) t ∈
          Tile.Construction.Platform.TileNumbering.platform.tileSet) ↔
    (∀ t ∈ centreTiles mask, ∃ f, ∃ i : (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).Index,
      (Tile.Construction.Labels.Inventory.r5Inventory.family f).gen i =
        mapTile (runtimeLabel ∘ sideLabel 0) t) :=
  @Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC_input_proof
end
