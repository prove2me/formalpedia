-- Prove2me | Definitions.hex_3b.hex_fb.Def_Tile_Construction_Take_LastNative
-- name    : Tile_Construction_Take_LastNative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:14:38.659933+00:00
-- url     : https://prove2.me/theorems/3bfb2740-5270-4d45-a21d-66e73c955df5
-- title:
--   Tile.Construction.Take.LastNative
-- statement:
--   `take_last` for the native all-code R5 data (A7 C3–C4; BOARD P9/P15, I2).
--
--   Definition layer of module `Tile.Construction.Take.LastNative` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/LastNative.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6a.hex_78.Def_Tile_Construction_Native_SeedGate_grp

set_option autoImplicit false

namespace Tile.Construction.Take.LastNative

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The native all-code R5 data (`Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData`). -/
noncomputable abbrev ND : Tile.Construction.Model.Witness.R5CodeData
    Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode :=
  Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder

end Native

end Tile.Construction.Take.LastNative


