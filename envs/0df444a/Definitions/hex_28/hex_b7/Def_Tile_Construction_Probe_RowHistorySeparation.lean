-- Prove2me | Definitions.hex_28.hex_b7.Def_Tile_Construction_Probe_RowHistorySeparation
-- name    : Tile_Construction_Probe_RowHistorySeparation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:17:56.755021+00:00
-- url     : https://prove2.me/theorems/28b74c21-9b7d-4df3-8d85-e261db6028cc
-- title:
--   Tile.Construction.Probe.RowHistorySeparation
-- statement:
--   Separation of actual PROBE row and reset effects from later vacancies.
--
--   Definition layer of module `Tile.Construction.Probe.RowHistorySeparation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/RowHistorySeparation.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Init.Core
import Init.Data.Bool
import Init.Data.Fin.Basic
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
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

namespace Tile.Construction.Probe.RowHistorySeparation

/-- Actual reset class locations.  Classes 0 and 1 are at the final column;
class 2 is strictly west; classes 3 and 4 are at the first column. -/
def resetColumn (r k : ℕ) (a : ℤ) : Prop :=
  -(r : ℤ) ≤ a ∧ a ≤ 0 ∧
    (k = 0 ∨ k = 1 → a = 0) ∧
    (k = 2 → a < 0) ∧
    (k = 3 ∨ k = 4 → a = -(r : ℤ))

end Tile.Construction.Probe.RowHistorySeparation


