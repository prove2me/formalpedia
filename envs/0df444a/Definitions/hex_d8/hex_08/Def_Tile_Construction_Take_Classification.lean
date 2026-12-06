-- Prove2me | Definitions.hex_d8.hex_08.Def_Tile_Construction_Take_Classification
-- name    : Tile_Construction_Take_Classification
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:42:51.662799+00:00
-- url     : https://prove2.me/theorems/d80862c5-6fbd-5e9d-8983-28cbade67b61
-- title:
--   Tile.Construction.Take.Classification
-- statement:
--   TAKE classification, no seed-centre birth, and a TAKE-free native seed.
--
--   Definition layer of module `Tile.Construction.Take.Classification` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/Classification.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp

set_option autoImplicit false

namespace Tile.Construction.Take.Classification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead Tile.Construction.Passes.Cbp.TakeExclusion

/-- A tile that is neither the SEED centre nor a prime TAKE tile. -/
def Excl (t : TileType 3 (GluePort String)) : Prop :=
  NSTile t ∧ ∀ (i : Fin 4) (k : Nat), ¬ Tile.Construction.Take.Prime.TakePrime i k t

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Classification


