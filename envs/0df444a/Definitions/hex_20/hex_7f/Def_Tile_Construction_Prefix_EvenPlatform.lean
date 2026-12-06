-- Prove2me | Definitions.hex_20.hex_7f.Def_Tile_Construction_Prefix_EvenPlatform
-- name    : Tile_Construction_Prefix_EvenPlatform
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:56:19.252621+00:00
-- url     : https://prove2.me/theorems/207f9375-6476-57fc-816a-ffab1619759e
-- title:
--   Tile.Construction.Prefix.EvenPlatform
-- statement:
--   Installed receivers of an even stitch label.
--
--   Definition layer of module `Tile.Construction.Prefix.EvenPlatform` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenPlatform.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenPlatform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The four private heads of the even splice.  The seal head is refined to the retained cap
edges (the cap re-entry output); ORIGIN_E_SEAL presents the even seal head edge 5. -/
def evenHeads : List String :=
  ["c43-r1-Q6SER-working-reset-even[", "c43-r1-Q6SER-direct-return-even[",
   "c43-r1-Q6RET-even[", "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,cap,"]

/-- A label under an even head. -/
abbrev EvenCls (s : String) : Prop := HeadIn evenHeads s

/-- The four catalogue schemas that are not excluded by their stem grammar. -/
def Residual : Inv.Fam → Prop
  | .z10b _ | .q6e _ | .f _ | .q6eStitch _ => True
  | _ => False

/-- Stems of the Z10B core components other than PROBE, and of the even station. -/
def coreStems : List String :=
  ["c43-r1-n", "z", "c43-r1-g", "c43-r1-r", "c43-r1-e", "c43-r1-Q6SER[",
   "c43-r1-Q6SER-double-", "c43-r1-Q6SEAL-mark[", "c43-r1-Q6SER-working-reset[",
   "c43-r1-Q6SER-periodic-return[", "c43-r1-Q6SER-direct-return[", "c43-r1-Q6SEAL-odd["]

end Tile.Construction.Prefix.EvenPlatform


