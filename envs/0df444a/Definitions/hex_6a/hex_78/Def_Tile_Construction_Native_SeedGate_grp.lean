-- Prove2me | Definitions.hex_6a.hex_78.Def_Tile_Construction_Native_SeedGate_grp
-- name    : Tile_Construction_Native_SeedGate_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:35:25.298803+00:00
-- url     : https://prove2.me/theorems/6a788204-e7b1-56b9-b40d-9f8de7897853
-- title:
--   Native.SeedGate and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Native.SeedFieldsAllCode`, `Tile.Construction.Native.SeedGate`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Seed_AllCodeSeedStockCentre_hstockC_input`, `Tile_Construction_Seed_AllFrameStockTransport_productiveSideKey_stock_iff_generator`, `Tile_Construction_Seed_AllFrameStockTransport_productiveSideKey_generator`, `Tile_Construction_Native_SeedGate_active_gate_present`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SeedFieldsAllCode.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SeedGate.lean

import Theorems.hex_04.hex_65.Thm_Tile_Construction_Seed_AllCodeSeedStockCentre_hstockC_input
import Theorems.hex_45.hex_f1.Thm_Tile_Construction_Seed_AllFrameStockTransport_productiveSideKey_stock_iff_generator
import Theorems.hex_1b.hex_c3.Thm_Tile_Construction_Seed_AllFrameStockTransport_productiveSideKey_generator
import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Theorems.hex_05.hex_29.Thm_Tile_Construction_Native_SeedGate_active_gate_present

-- source: Tile.Construction.Native.SeedFieldsAllCode
section

set_option autoImplicit false

namespace Tile.Construction.Native.SeedFieldsAllCode

open Tile.ATAM Tile.Geometry Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- Every valid singleton code has a native certified seed at arbitrary scale
predecessor and decoder. Both stock arguments are derived from installed
source generators, with no frame, tile-count, or mask restriction. -/
noncomputable def nativeSeedCertified (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) : Tile.Construction.Native.SeedFields.NativeSeedCertified code
        hcode := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  refine Tile.Construction.Native.SeedFields.nativeSeedCertifiedOfInput code hcode input
    input.seed_eq scalePred decoder ?_ ?_
  · exact (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC_input (input.mask hcode)).mpr
      (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC (input.mask hcode))
  · exact (Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_stock_iff_generator
      (input.mask hcode)).mpr
      (Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_generator (input.mask hcode))

/-- The concrete native code data underlying the all-code seed certificate. -/
noncomputable def nativeSeedData (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) :
    Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
        Tile.Construction.Platform.TileNumbering.tileIndex code hcode :=
  (nativeSeedCertified code hcode hseed scalePred decoder).data

end Tile.Construction.Native.SeedFieldsAllCode



end

-- source: Tile.Construction.Native.SeedGate
section

set_option autoImplicit false

namespace Tile.Construction.Native.SeedGate

open Tile.Geometry Tile.Simulation

open Tile.Construction.Prefix.Source

/-- This is the source odd-HEAD LU, on *all six faces*, rather
than a replacement tile with just a matching public port. -/
theorem odd_head_lu_spelling :
    Tile.Construction.Prefix.Spelling.physicalSpell
        (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu) =
      Tile.Construction.Seed.FirstAttach.firstReaderTile := by
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- Local source/stock seam: four frames, one specific gate and
one specific first LU. No search through any inventory. -/
theorem native_gate_odd_reader_port (j : Fin 4) :
    ∃ g : String,
      Tile.Construction.Native.KeyData.tdnGate j false Tile.Checker.TreeStock.zp = some g ∧
      (Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Prefix.Spelling.physicalSpell
          (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu)))
        Tile.Checker.TreeStock.zm = some g := by
  refine ⟨Tile.Construction.Family.F0TaggedCore.render
      (Tile.Construction.Prefix.NativeSpell.loHead, j),
    Tile.Construction.Prefix.NativeSpell.tdnGate_zp_false j, ?_⟩
  rw [odd_head_lu_spelling]
  simpa only [Tile.Construction.Prefix.NativeSpell.readerTile] using
    (Tile.Construction.Prefix.NativeSpell.readerTile_zm j)

/-- Precisely the original M3 §4.2 anchor, requiring nothing
except activity of the chosen literal native branch. -/
noncomputable def seed_anchor_of_active
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (branch : Fin 4)
    (hactive : (nativeSeedInput code hseed).mask hcode branch = true) :
    SeedQ6Anchor code hcode hseed := by
  refine {
    branch := branch
    active := hactive
    gateTile := Tile.Construction.Native.KeyData.tdnGate
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false
    gate_present := active_gate_present code hcode hseed branch hactive
    gate_port := ?_
  }
  change ∃ g : String,
    Tile.Construction.Native.KeyData.tdnGate
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false Tile.Checker.TreeStock.zp =
          some g ∧
    (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
      (Tile.Construction.Prefix.Spelling.physicalSpell
        (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu)))
      Tile.Checker.TreeStock.zm = some g
  exact native_gate_odd_reader_port (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)

end Tile.Construction.Native.SeedGate



end


