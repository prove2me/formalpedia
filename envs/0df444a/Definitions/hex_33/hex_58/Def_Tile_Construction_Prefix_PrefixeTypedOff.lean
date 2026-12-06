-- Prove2me | Definitions.hex_33.hex_58.Def_Tile_Construction_Prefix_PrefixeTypedOff
-- name    : Tile_Construction_Prefix_PrefixeTypedOff
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:01:14.29182+00:00
-- url     : https://prove2.me/theorems/33582957-7eb1-455d-9060-bd96f5acdb52
-- title:
--   Tile.Construction.Prefix.PrefixeTypedOff
-- statement:
--   Labels outside the fine odd Q6SER namespace: the predicate `Off`.
--
--   Definition layer of module `Tile.Construction.Prefix.PrefixeTypedOff` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixeTypedOff.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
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

namespace Tile.Construction.Prefix.PrefixeTypedOff

/-- The 43 fine heads of the odd Q6SER station labels (role, parity `o`, name root `Q6SER.`),
as character lists: the grammar heads `Tile.Construction.Prefix.NorthStationHeads.oddHeadsL` (the
fifteen north heads, the same fifteen under the tail wrapper, the thirteen other Q6SER heads; same
entries, same order, as `Tile.Construction.Family.OwnedFrameZero.oddHeads`). -/
def oddHeadsC : List (List Char) := Tile.Construction.Prefix.NorthStationHeads.oddHeadsL

/-- The double `downlabel` wrapper of a tail station. -/
def wrapC : List Char := ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '[']

/-- **`ℓ` followed by anything has no fine odd Q6SER head.** -/
def Off (ℓ : String) : Prop :=
  ∀ (rest : List Char), ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList ++ rest

/-- A character stem prefix-incomparable with every fine odd head. -/
def SepC (p : List Char) : Prop := ∀ c ∈ oddHeadsC, ¬ p <+: c ∧ ¬ c <+: p

instance (p : List Char) : Decidable (SepC p) := by
  unfold SepC; infer_instance

end Tile.Construction.Prefix.PrefixeTypedOff


