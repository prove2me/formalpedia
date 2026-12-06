-- Prove2me | Definitions.hex_41.hex_8f.Def_Tile_Construction_Prefix_EvenFStem
-- name    : Tile_Construction_Prefix_EvenFStem
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:49:23.2238+00:00
-- url     : https://prove2.me/theorems/418f4a6c-d830-5cbd-a92c-58a98429d3a9
-- title:
--   Tile.Construction.Prefix.EvenFStem
-- statement:
--   F against the even station heads: the stem predicate and its leaf tactic.
--
--   Definition layer of module `Tile.Construction.Prefix.EvenFStem` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenFStem.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_84.hex_9e.Def_Tile_Construction_Prefix_EvenStationHeads

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Prefix.EvenStationHeads (heads EvenNs)

open Tile.Construction.Passes.Lift.SpellChars

/-- The station heads as explicit character lists: the list generated from the even spelling
grammar, `Tile.Construction.Prefix.EvenStationHeads.headsChars`. -/
def headsC : List (List Char) := Tile.Construction.Prefix.EvenStationHeads.headsChars

/-- A character prefix incomparable with every station head. -/
def SepC (pc : List Char) : Prop := ∀ q ∈ headsC, ¬ pc <+: q ∧ ¬ q <+: pc

instance sepCDecidable (pc : List Char) : Decidable (SepC pc) := by
  unfold SepC; infer_instance

/-- `s` begins with a literal separated from every station head. -/
def Stem (s : String) : Prop := ∃ pc : List Char, SepC pc ∧ pc <+: s.toList

abbrev Pre := Stem

end Tile.Construction.Prefix.Q6EvenFExclusion


