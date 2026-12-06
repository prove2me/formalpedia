-- Prove2me | Definitions.hex_db.hex_eb.Def_Tile_Construction_Native_ExecutableCompiler_part2_grp
-- name    : Tile_Construction_Native_ExecutableCompiler_part2_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:22:59.422887+00:00
-- url     : https://prove2.me/theorems/dbeb2a9d-d8b0-5853-a25b-54872544648f
-- title:
--   Native.ExecutableCompiler and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Native.IntakeSeparation`, `Tile.Construction.Native.SeedFields`, `Tile.Construction.Native.BoardS`, `Tile.Construction.Native.ExecutableCompiler`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Native_ExecutableCompiler_compile_primrec`, `Tile_Construction_Native_ExecutableCompiler_compile_correct`, `Tile_Construction_Seed_CodeBuilderSeedFields_seedFields_of_emitted`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/IntakeSeparation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SeedFields.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/BoardS.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/ExecutableCompiler.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_b3.hex_1d.Def_Tile_Construction_Native_StringDecodeTables
import Definitions.hex_e9.hex_37.Def_Tile_Construction_Seed_CodeBuilderSeed_part2
import Definitions.hex_e9.hex_62.Def_Tile_Simulation_ExecutableCompiler
import Definitions.hex_5e.hex_18.Def_Tile_Construction_Return_CdCoherence
import Theorems.hex_1f.hex_aa.Thm_Tile_Construction_Seed_CodeBuilderSeedFields_seedFields_of_emitted
import Definitions.hex_b4.hex_6d.Def_Tile_Construction_Intake_TailConcrete
import Definitions.hex_9b.hex_ca.Def_Tile_Construction_Native_ExecutableCompiler_grp
import Definitions.hex_c4.hex_39.Def_Tile_Simulation_CanonicalProgram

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

/-- Apex coordinates BEFORE the injective lane placement. -/
def apexLocal (C M m : ℕ) (k : Fin 55) : Cell :=
  Position.translate (retBase C M)
    (Position.translate (apexOff k) (Tile.Construction.Return.RetNativeJ.claimPos (M + 1) m))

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

/-- Build seed data from an explicit canonical singleton input. -/
noncomputable def nativeSeedDataOfInput (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (input : Tile.Construction.Seed.CodeBuilderSeedInput.Input code)
    (hseed : code.seed = [input.entry]) (scalePred : ℕ)
    (decoder : List (Option ℕ))
    (hstockC : ∀ t ∈ Tile.Construction.Seed.MacroSeedValid.centreTiles (input.mask hcode),
      Tile.Construction.Seed.MacroSeedGlue.mapTile
          (Tile.Construction.Seed.Inventory.runtimeLabel ∘
              Tile.Construction.Seed.MacroSeedValid.sideLabel 0) t ∈
        Tile.Construction.Platform.TileNumbering.platform.tileSet)
    (hstockS : ∀ k, input.mask hcode k = true →
      ∀ t, Tile.Construction.Seed.MacroSeedValid.SideKey t →
        Tile.Construction.Seed.MacroSeedGlue.mapTile
            (Tile.Construction.Seed.Inventory.runtimeLabel ∘
                Tile.Construction.Seed.MacroSeedValid.sideLabel k)
            (Tile.ATAM.rotateTile (Tile.Construction.Seed.MacroSeedValid.qt k) t) ∈
          Tile.Construction.Platform.TileNumbering.platform.tileSet) :
    Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
        Tile.Construction.Platform.TileNumbering.tileIndex code hcode := by
  have hseedLen : code.seed.length = 1 := by rw [hseed]; rfl
  refine Tile.Construction.Seed.CodeBuilderSeed.codeDataOfSeed
    (platform := Tile.Construction.Platform.TileNumbering.platform) code hcode
        Tile.Construction.Platform.TileNumbering.tileIndex
    (Tile.Construction.Native.StringDecodeTables.nativeDecodeTables code hcode hseedLen)
    Tile.Construction.Seed.Inventory.runtimeLabel scalePred decoder input.origin
    (input.mask hcode) (input.words hcode)
    ?_ ?_ ?_ ?_
  · exact input.words_length hcode
  · assumption
  · assumption
  · intro a
    change 0 < 1
    exact Nat.zero_lt_one

/-- A native code data value together with the three emitted-seed fields. -/
structure NativeSeedCertified (code : CanonicalTargetCode 2) (hcode : code.Valid) where
  data :
      Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode
  represented : data.representation.represented Tile.Construction.Encoding.GridLayout.slice
      data.simulator.seed = (code.system hcode).seed
  quiescent : data.representation.AnchorDecoded Tile.Construction.Encoding.GridLayout.slice
      data.anchor data.simulator.seed
  blockNear : System.StatewiseHolds data.simulator
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented
        data.representation Tile.Construction.Encoding.GridLayout.slice data.simulator)
      data.simulator.seedState

/-- The emitted native data is certified at any scale predecessor and decoder. -/
noncomputable def nativeSeedCertifiedOfInput (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (input : Tile.Construction.Seed.CodeBuilderSeedInput.Input code)
    (hseed : code.seed = [input.entry]) (scalePred : ℕ)
    (decoder : List (Option ℕ))
    (hstockC : ∀ t ∈ Tile.Construction.Seed.MacroSeedValid.centreTiles (input.mask hcode),
      Tile.Construction.Seed.MacroSeedGlue.mapTile
          (Tile.Construction.Seed.Inventory.runtimeLabel ∘
              Tile.Construction.Seed.MacroSeedValid.sideLabel 0) t ∈
        Tile.Construction.Platform.TileNumbering.platform.tileSet)
    (hstockS : ∀ k, input.mask hcode k = true →
      ∀ t, Tile.Construction.Seed.MacroSeedValid.SideKey t →
        Tile.Construction.Seed.MacroSeedGlue.mapTile
            (Tile.Construction.Seed.Inventory.runtimeLabel ∘
                Tile.Construction.Seed.MacroSeedValid.sideLabel k)
            (Tile.ATAM.rotateTile (Tile.Construction.Seed.MacroSeedValid.qt k) t) ∈
          Tile.Construction.Platform.TileNumbering.platform.tileSet) :
              NativeSeedCertified code hcode := by
  let D : Tile.Construction.Model.Witness.R5CodeData
      Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode := by
    refine nativeSeedDataOfInput code hcode input hseed scalePred decoder ?_ ?_
    · assumption
    · assumption
  have hDn : D.n = code.tiles.length := by rfl
  have hlenD : ∀ k, (input.words hcode k).length = Tile.Construction.Model.Scale.wordLengthR5
      D.n := by
    intro k
    rw [hDn]
    exact input.words_length hcode k
  have hcenterD : ∀ i, ((D.center i : Fin D.scale) : ℕ) =
      ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) : ℕ) := by
    intro i
    rfl
  have hprogD : D.program.seed = Tile.Construction.Seed.MacroSeedProgram.r5SeedList D.n
      (input.entry.1.decode 2) (input.mask hcode) (input.words hcode)
      (Tile.Construction.Seed.MacroSeedValid.r5Tid
          Tile.Construction.Platform.TileNumbering.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel D.n
        (input.entry.1.decode 2) (input.mask hcode) (input.words hcode)
        Tile.Construction.Seed.MacroSeedProgram.centreRel)
      (Tile.Construction.Seed.MacroSeedValid.r5Tid
          Tile.Construction.Platform.TileNumbering.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel D.n
        (input.entry.1.decode 2) (input.mask hcode) (input.words hcode)) := by
    rfl
  have hseedCD : D.seedOf (Tile.Construction.Seed.CodeBuilderSeedDecoder.seedCTile
      Tile.Construction.Seed.Inventory.runtimeLabel) =
      some (code.tileOfId input.entry.2) := by
    have hseedLen : code.seed.length = 1 := by rw [hseed]; rfl
    change (Tile.Construction.Native.StringDecodeTables.nativeDecodeTables code hcode
        hseedLen).seedOf
      (Tile.Construction.Seed.CodeBuilderSeedDecoder.seedCTile
          Tile.Construction.Seed.Inventory.runtimeLabel) =
        some (code.tileOfId input.entry.2)
    rw [Tile.Construction.Native.StringDecodeTables.nativeDecodeTables]
    rw [Tile.Construction.Native.CommonSeedSourceDecoder.seedCTile_runtimeLabel_eq_sourceCentre]
    change Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseedLen
      Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre =
          some (code.tileOfId input.entry.2)
    rw [Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf_centre]
    congr 2
    simp [hseed]
  have h : D.representation.represented Tile.Construction.Encoding.GridLayout.slice
      D.simulator.seed =
        (code.system hcode).seed ∧
      D.representation.AnchorDecoded Tile.Construction.Encoding.GridLayout.slice D.anchor
          D.simulator.seed ∧
      System.StatewiseHolds D.simulator
        (Tile.Blocks.DynamicalObligations.BlockNearRepresented
          D.representation Tile.Construction.Encoding.GridLayout.slice D.simulator)
        D.simulator.seedState := by
    refine Tile.Construction.Seed.CodeBuilderSeedFields.seedFields_of_emitted (D := D)
      (e := input.entry) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hseed
    · exact Tile.Construction.Seed.Inventory.runtimeLabel
    · exact input.mask hcode
    · exact input.words hcode
    · exact hlenD
    · assumption
    · exact hcenterD
    · exact hprogD
    · exact hseedCD
  exact ⟨D, h.1, h.2.1, h.2.2⟩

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

abbrev CTile := PhysicalTile 3 Port

abbrev CMap := Side → CTile → Tile3 String

/-- The actual RET KONN tile, not its one-face C'/D' reference stand-in. -/
def nativeKonn (s : Side) : Tile3 String :=
  Tile.Construction.Return.RetResidue.fS 2 s
    (Tile.Construction.Return.Generated.inventoryTileAt
        Tile.Construction.Return.CdNativeJ.konnR.row)

def konnPatch (s : Side) (g : CTile → Tile3 String) (t : CTile) : Tile3 String := by
  classical
  exact if t = Tile.Construction.Return.CdNativeJ.konnTile then nativeKonn s else g t

/-- Place the KONN patch in the fallback of fCS, not over its c0/gate pins. -/
def fCS' (s : Side) (g : CTile → Tile3 String) : CTile → Tile3 String :=
  Tile.Construction.Family.GateFibre3.fCS s (konnPatch s g)

def nativeCd : CMap := fun s => fCS' s (Tile.Construction.Return.CdCoherence.spellCD 2 s)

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

end

end Tile.Construction.Native.ExecutableCompiler



end


