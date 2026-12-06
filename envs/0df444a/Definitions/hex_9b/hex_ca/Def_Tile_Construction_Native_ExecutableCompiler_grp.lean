-- Prove2me | Definitions.hex_9b.hex_ca.Def_Tile_Construction_Native_ExecutableCompiler_grp
-- name    : Tile_Construction_Native_ExecutableCompiler_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:31:08.822428+00:00
-- url     : https://prove2.me/theorems/9bca0870-d822-5155-98ef-2e2f8e08e019
-- title:
--   Native.ExecutableCompiler and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Native.SingletonCompiler`, `Tile.Construction.Native.ExecutableCompiler`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SingletonCompiler.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/ExecutableCompiler.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_76.hex_80.Def_Tile_Simulation_CanonicalSingletonRoot
import Definitions.hex_a6.hex_2d.Def_Tile_Simulation_SeedListSearch
import Definitions.hex_b2.hex_16.Def_Tile_Construction_Native_ProgramSerialization
import Definitions.hex_00.hex_82.Def_Tile_Simulation_BlockEnvelope

-- source: Tile.Construction.Native.SingletonCompiler
section

set_option autoImplicit false

namespace Tile.Construction.Native.SingletonCompiler

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.ProgramSerialization

open Tile.Construction.Native.SeedRaw (nativeSeedRaw)

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The emitted program of a target code. -/
noncomputable def compileSingleton (code : CanonicalTargetCode 2) : ProgramData :=
  ⟨Tile.Construction.Platform.ExecutableScale.scalePred code, nativeSeedRaw code, decoderRows code⟩

end Tile.Construction.Native.SingletonCompiler



end

-- source: Tile.Construction.Native.ExecutableCompiler
section

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableCompiler

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Simulation.CanonicalSingletonRoot

open Tile.Simulation.SeedListReplay Tile.Simulation.SeedListSearch

open Tile.Simulation.BlockEnvelope

open Tile.Construction.Native.ProgramSerialization (decoderRows)

open Tile.Construction.Native.SeedRaw (nativeSeedRaw)

open Tile.Construction.Native.SingletonCompiler (compileSingleton)

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The block side of the native scale. -/
def sideOf (code : CanonicalTargetCode 2) : ℕ := Tile.Construction.Model.Scale.scaleR5
    code.tiles.length

/-- The rank decoder of the rooted code. -/
def rowR (code : CanonicalTargetCode 2) (rank : ℕ) : Option ℕ :=
  Tile.Construction.Native.ExecutableDecoder.row (rootCode code) rank

/-- The envelope of the target seed. -/
def envR (code : CanonicalTargetCode 2) : List (List ℤ) := envC (sideOf code) code.seed

/-- The realization test for the target seed. -/
def acceptR (code : CanonicalTargetCode 2) (L : List SeedPlacementCode) : Bool :=
  accept Tile.Construction.Platform.Platform.tileIndex (sideOf code) (rowR code) code L

/-- The emitted seed list. -/
def compileSeed (code : CanonicalTargetCode 2) : List SeedPlacementCode :=
  grow Tile.Construction.Platform.Platform.tileIndex (nativeSeedRaw (rootCode code)) (envR code)
      (acceptR code)
    (envR code).length

/-- **The compiler.** -/
def compile (code : CanonicalTargetCode 2) : ProgramData :=
  ⟨Tile.Construction.Platform.ExecutableScale.scalePred code, compileSeed code,
      decoderRows (rootCode code)⟩

end

end Tile.Construction.Native.ExecutableCompiler



end


