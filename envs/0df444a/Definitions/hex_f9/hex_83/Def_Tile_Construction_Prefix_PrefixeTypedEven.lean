-- Prove2me | Definitions.hex_f9.hex_83.Def_Tile_Construction_Prefix_PrefixeTypedEven
-- name    : Tile_Construction_Prefix_PrefixeTypedEven
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:03:55.018384+00:00
-- url     : https://prove2.me/theorems/f983cb13-d4ea-46e2-bda1-e7c05ec7d5d6
-- title:
--   Tile.Construction.Prefix.PrefixeTypedEven
-- statement:
--   The typed even Q6SER station spells no label under a fine odd head.
--
--   Definition layer of module `Tile.Construction.Prefix.PrefixeTypedEven` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixeTypedEven.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c2.hex_05.Def_Tile_Construction_Prefix_PrefixStructuralReader
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

/-- North ports of parity `e`. -/
def NorthEven : NorthPort → Prop
  | .lo p _ _ => p = false
  | .ln p _ _ => p = false
  | .bi p _ => p = false
  | .cp p _ => p = false
  | .branch p _ _ => p = false
  | .q p _ _ => p = false
  | .d p _ _ => p = false
  | .sa p _ _ => p = false
  | .store tr _ => tr.parity = false
  | .northPath tr _ => tr.parity = false
  | .evenJog tr _ => tr.parity = false
  | .evenDrop tr _ => tr.parity = false
  | .oddRepair tr _ => tr.parity = false
  | .returnPath tr _ => tr.parity = false
  | .bridge tr _ _ => tr.parity = false

/-- The typed labels of the even station. -/
def EvenL : Label → Prop
  | .north g => NorthEven g
  | .downDown (.north g) => NorthEven g
  | .downDown _ => False
  | .entryRoute => False
  | .guide p _ _ => p = false
  | .resetStart p _ => p = false
  | .doubleIn p _ _ => p = false
  | .doubleOut p _ _ => p = false
  | .doubleEdge p _ _ _ => p = false
  | .markIn p _ => p = false
  | .markEdge p _ _ => p = false
  | .backwriteIn => True
  | .backwriteEdge _ => False
  | .backwriteResume => True

/-- All face labels are even north ports (the raw north17 cells). -/
def PureE (t : PhysicalTile 3 Label) : Prop :=
  ∀ e l, t e = some l → ∃ g, l = .north g ∧ NorthEven g

/-- All face labels are even. -/
def AllEven (t : PhysicalTile 3 Label) : Prop := ∀ e l, t e = some l → EvenL l

end Tile.Construction.Prefix.PrefixeTypedEven


