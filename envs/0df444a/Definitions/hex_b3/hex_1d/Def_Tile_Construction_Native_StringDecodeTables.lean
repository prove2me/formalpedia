-- Prove2me | Definitions.hex_b3.hex_1d.Def_Tile_Construction_Native_StringDecodeTables
-- name    : Tile_Construction_Native_StringDecodeTables
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:13:51.082318+00:00
-- url     : https://prove2.me/theorems/b31d066e-c1dc-4fc6-b46f-36b77768447a
-- title:
--   Tile.Construction.Native.StringDecodeTables
-- statement:
--   Concrete common-String R5 decode tables.
--
--   Definition layer of module `Tile.Construction.Native.StringDecodeTables` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/StringDecodeTables.lean

import Definitions.hex_1a.hex_62.Def_Tile_Construction_Native_SeedRaw_grp
import Definitions.hex_6e.hex_06.Def_Tile_Construction_Model_DecodeTables
import Definitions.hex_64.hex_2f.Def_Tile_Construction_Native_CommonSeedSourceDecoder

set_option autoImplicit false

namespace Tile.Construction.Native.StringDecodeTables

open Tile.ATAM Tile.Simulation

open Tile.Construction.Model.CodeBuilderTables

/-- The intended six-field common-String decoder record for an arbitrary valid
canonical code with one target seed entry. -/
noncomputable def nativeDecodeTables (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) :
    R5DecodeTables (L := String) code hcode where
  seedOf := Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed
  sideOf := Tile.Construction.Native.CommonDecoder.sideOf
  IsTake d k τ := Tile.Construction.Native.CommonSelectSourceDecoder.IsTake
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ
  IsPass d k τ := Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ
  take_not_pass d k τ :=
    Tile.Construction.Native.CommonSelectSourceDecoder.take_not_pass
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ
  seed_names := Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf_names code hcode hseed

end Tile.Construction.Native.StringDecodeTables


