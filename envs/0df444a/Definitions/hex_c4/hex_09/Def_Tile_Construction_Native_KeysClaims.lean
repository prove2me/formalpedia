-- Prove2me | Definitions.hex_c4.hex_09.Def_Tile_Construction_Native_KeysClaims
-- name    : Tile_Construction_Native_KeysClaims
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:06:53.50292+00:00
-- url     : https://prove2.me/theorems/c4097645-7f21-5e52-9247-abbbbf541770
-- title:
--   Tile.Construction.Native.KeysClaims
-- statement:
--   Static native inputs of `nativeR5Params` on the actual all-code seed data.
--
--   Definition layer of module `Tile.Construction.Native.KeysClaims` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/KeysClaims.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6a.hex_78.Def_Tile_Construction_Native_SeedGate_grp

set_option autoImplicit false

namespace Tile.Construction.Native.KeysClaims

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Native.CommonRaceSourceDecoder (framedClaim)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- The actual all-code native data (abbreviation). -/
noncomputable abbrev nD (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
        Tile.Construction.Platform.TileNumbering.tileIndex code hcode :=
  Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder

end Tile.Construction.Native.KeysClaims


