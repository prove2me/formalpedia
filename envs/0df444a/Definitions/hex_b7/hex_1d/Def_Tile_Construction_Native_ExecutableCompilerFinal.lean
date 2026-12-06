-- Prove2me | Definitions.hex_b7.hex_1d.Def_Tile_Construction_Native_ExecutableCompilerFinal
-- name    : Tile_Construction_Native_ExecutableCompilerFinal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-28T13:08:46.136872+00:00
-- url     : https://prove2.me/theorems/b71d4fe2-5af2-59d1-8303-91e33a4b0ef0
-- title:
--   Native.ExecutableCompiler and 3 more modules late part
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Native.IntakeSeparation`, `Tile.Construction.Native.SeedFields`, `Tile.Construction.Native.BoardS`, `Tile.Construction.Native.ExecutableCompiler`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Native_ExecutableCompiler_compile_primrec`, `Tile_Construction_Native_ExecutableCompiler_compile_correct`, `Tile_Construction_Seed_CodeBuilderSeedFields_seedFields_of_emitted`, which must be Proved before it is published.
--
--   Definition layer of module `Native.ExecutableCompiler and 3 more modules` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the declarations of the module that use its theorem nodes (`compile_computable`, `compiler`), copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/IntakeSeparation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SeedFields.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/BoardS.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/ExecutableCompiler.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_db.hex_eb.Def_Tile_Construction_Native_ExecutableCompiler_part2_grp
import Theorems.hex_df.hex_64.Thm_Tile_Construction_Native_ExecutableCompiler_compile_primrec
import Theorems.hex_9a.hex_f6.Thm_Tile_Construction_Native_ExecutableCompiler_compile_correct

-- source: Tile.Construction.Native.IntakeSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Native.IntakeSeparation

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

open Tile.Construction.Prefix.ReaderRetFrame (qFrame retBase)

open Tile.Construction.Intake.TailConcrete (apexOff)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Native.IntakeSeparation



end

-- source: Tile.Construction.Native.SeedFields
section

set_option autoImplicit false

namespace Tile.Construction.Native.SeedFields

open Tile.ATAM Tile.Geometry Tile.Simulation

end Tile.Construction.Native.SeedFields



end

-- source: Tile.Construction.Native.BoardS
section

set_option autoImplicit false

set_option quotPrecheck false

namespace Tile.Construction.Native.BoardS

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Labels.CDprime (Port sourceFaces)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Model.ServiceInstallLayout (Payload opp)

open Tile.Construction.Chain.Footprint (ChainTemplates)

noncomputable section

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))

local notation "D₀" => nD code hcode hseed scalePred decoder

local notation "sel₀" => nativeSelT code hcode hseed scalePred decoder 2

local notation "DA" => DArgs code hcode hseed scalePred decoder

end Native

end

end Tile.Construction.Native.BoardS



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

theorem compile_computable : Computable compile := compile_primrec.to_comp

/-- **The executable compiler for all temperature-one targets.** -/
def compiler :
    ExecutableCompiler Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice (fun code => code.temperature = 1) where
  compile := compile
  compile_computable := compile_computable
  correct := fun code h1 hcode => compile_correct code hcode h1

end

end Tile.Construction.Native.ExecutableCompiler



end


