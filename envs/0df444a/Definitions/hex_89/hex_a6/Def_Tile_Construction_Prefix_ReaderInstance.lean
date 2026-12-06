-- Prove2me | Definitions.hex_89.hex_a6.Def_Tile_Construction_Prefix_ReaderInstance
-- name    : Tile_Construction_Prefix_ReaderInstance
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T02:28:20.429558+00:00
-- url     : https://prove2.me/theorems/89a6b30a-b0c4-54f0-b0e1-1dfe6a255730
-- title:
--   Tile.Construction.Prefix.ReaderInstance
-- statement:
--   The Q6SER pass on the real n = 1 word: the entry cut is met.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderInstance` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderInstance.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_37.hex_73.Def_Tile_Checker_FiniteSeedCertificate
import Definitions.hex_29.hex_2b.Def_Tile_Construction_Prefix_PrefixReader

set_option autoImplicit false

set_option Elab.async false

namespace Tile.Construction.Prefix.ReaderInstance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader

open Tile.Construction.Prefix.ReaderWord (qrun)

/-- The seed manifest of a list of `(position, stock row)` entries. -/
def manifestOf (L : List (Position 3 × Nat)) : Manifest 3 Label :=
  L.map fun e => ⟨e.1, tileOf e.2⟩

/-- The spanning-tree certificate of a seed: the positions in order (root
first) with their parent steps. -/
def treeOf (L : List (Position 3 × Nat)) (parents : List (ParentStep 3)) : SpanningTreeCert 3 :=
  ⟨L.map Prod.fst, parents⟩

end Tile.Construction.Prefix.ReaderInstance


