-- Prove2me | Definitions.hex_7c.hex_e2.Def_Tile_Construction_Platform_Construction
-- name    : Tile_Construction_Platform_Construction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:01:56.679471+00:00
-- url     : https://prove2.me/theorems/7ce2f82e-a825-5a12-ac56-e29186aaa749
-- title:
--   Tile.Construction.Platform.Construction
-- statement:
--   The fixed repaired construction. The singleton input determines the native.
--
--   Definition layer of module `Tile.Construction.Platform.Construction` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Seed_Seed_productive_side_stock`, `Tile_Construction_Seed_Seed_centre_stock`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Platform/Construction.lean

import Theorems.hex_b0.hex_af.Thm_Tile_Construction_Seed_Seed_productive_side_stock
import Definitions.hex_e9.hex_37.Def_Tile_Construction_Seed_CodeBuilderSeed_part2
import Definitions.hex_53.hex_8a.Def_Tile_Construction_Take_PrimeLayout
import Theorems.hex_67.hex_09.Thm_Tile_Construction_Seed_Seed_centre_stock

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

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

/-- The registered repaired data, built from the actual singleton native input
and the generic emitted-seed constructor. No dynamical fields are imported. -/
noncomputable def codeData (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat)) :
    R5CodeData Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex code hcode :=
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  Tile.Construction.Seed.CodeBuilderSeed.codeDataOfSeed code hcode
      Tile.Construction.Platform.Platform.tileIndex
    (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed)
        Tile.Construction.Seed.Inventory.runtimeLabel
    scalePred decoder input.origin (input.mask hcode) (input.words hcode)
    (input.words_length hcode) (Tile.Construction.Seed.Seed.centre_stock (input.mask hcode))
    (Tile.Construction.Seed.Seed.productive_side_stock (input.mask hcode))
        Tile.Construction.Seed.Seed.runtime_glue_pos

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

/-- The fixed simulator S* initialized by the newly numbered native seed. -/
noncomputable def simulator : System 3 String :=
  (codeData code hcode hseed scalePred decoder).simulator

/-- The positional prime layout L'. -/
noncomputable def layout : CommitLayout
    (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (PhysicalTile 3 String) (Fin 4) (TileType 2 (GluePort code.Label)) :=
  (codeData code hcode hseed scalePred decoder).layout

/-- The representation R' of the registered repaired construction. -/
noncomputable def representation : Blocks.Representation 3 2
    (Tile.Construction.Model.Repr.blockScale code.tiles.length) (PhysicalTile 3 String)
    (TileType 2 (GluePort code.Label)) :=
  (codeData code hcode hseed scalePred decoder).representation

theorem simulator_stock :
    (simulator code hcode hseed scalePred decoder).tileSet =
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  change Tile.Construction.Platform.Platform.platform.tileSet =
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock
  exact Tile.Construction.Platform.Platform.platform_stock

theorem simulator_temperature : (simulator code hcode hseed scalePred decoder).temperature = 1 :=
  (codeData code hcode hseed scalePred decoder).temperatureOne

/-- All decoder tables are the prime tables, with the unchanged positional reader. -/
theorem layout_eq_positional : layout code hcode hseed scalePred decoder =
    Tile.Construction.Native.CommitLegal.positionalLayout
        (Tile.Construction.Model.Repr.centerOff code.tiles.length)
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).seedOf
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).sideOf
      (fun _ => Tile.Construction.Select.Sites.siteCount code.tiles.length)
          (Tile.Construction.Select.Sites.station code.tiles.length)
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).IsTake
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).IsPass
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).take_not_pass
      (Tile.Construction.Select.Sites.cand code code.tiles.length) := by
  simp only [layout, codeData, Tile.Construction.Seed.CodeBuilderSeed.codeDataOfSeed,
    Tile.Construction.Model.CodeBuilderTables.R5DecodeTables.toCodeData,
        Tile.Construction.Seed.CodeBuilderGeometry.ofCanonicalGeometry,
    R5CodeData.layout]

theorem representation_eq : representation code hcode hseed scalePred decoder =
    (layout code hcode hseed scalePred decoder).toRepresentation :=
  R5CodeData.representation.eq_1 (D := codeData code hcode hseed scalePred decoder)

end Tile.Construction.Platform.Construction


