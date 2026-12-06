-- Prove2me | Definitions.hex_53.hex_8a.Def_Tile_Construction_Take_PrimeLayout
-- name    : Tile_Construction_Take_PrimeLayout
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:50:24.933681+00:00
-- url     : https://prove2.me/theorems/538a323f-a5b3-4146-97e4-3000ade20ac6
-- title:
--   Tile.Construction.Take.PrimeLayout
-- statement:
--   Additive native prime tables, code data and representation. The installed.
--
--   Definition layer of module `Tile.Construction.Take.PrimeLayout` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/PrimeLayout.lean

import Definitions.hex_b3.hex_1d.Def_Tile_Construction_Native_StringDecodeTables
import Definitions.hex_8f.hex_8e.Def_Tile_Construction_Take_Prime

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeLayout

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Model.CodeBuilderTables

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

/-- The native table with only TAKE narrowed, at the source index sideIdx d. -/
noncomputable def primeDecodeTables (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) :
    R5DecodeTables (L := String) code hcode :=
  { Tile.Construction.Native.StringDecodeTables.nativeDecodeTables code hcode hseed with
    IsTake := fun d k τ => Tile.Construction.Take.Prime.TakePrime
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ
    take_not_pass := fun d k τ =>
      Tile.Construction.Take.Prime.takePrime_not_pass (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) k τ }

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))

end Tile.Construction.Take.PrimeLayout


