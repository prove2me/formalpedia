-- Prove2me | Definitions.hex_75.hex_2b.Def_Tile_Construction_Passes_ChoiceTransport
-- name    : Tile_Construction_Passes_ChoiceTransport
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:30:56.329821+00:00
-- url     : https://prove2.me/theorems/752bfe3e-bf06-44c7-8b51-713b7de13444
-- title:
--   Tile.Construction.Passes.ChoiceTransport
-- statement:
--   Transporting the choice-driver pass (the transport plan §0b, rows S1–S2).
--
--   Definition layer of module `Tile.Construction.Passes.ChoiceTransport` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/ChoiceTransport.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_81.hex_f0.Def_Tile_Checker_FiniteSingletonTraceCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Construction.Passes.Choice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {La Lb : Type*} [DecidableEq La] [DecidableEq Lb]

/-- Relocate a move's cell by `ρ` and rename its tile by `f`. -/
def mapMoveR (ρ : Position d → Position d) (f : PhysicalTile d La → PhysicalTile d Lb)
    (m : PhysicalMove d La) : PhysicalMove d Lb :=
  (ρ m.1, f m.2)

namespace Driver

end Driver

end Tile.Construction.Passes.Choice


