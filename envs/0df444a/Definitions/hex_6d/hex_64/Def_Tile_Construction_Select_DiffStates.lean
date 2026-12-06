-- Prove2me | Definitions.hex_6d.hex_64.Def_Tile_Construction_Select_DiffStates
-- name    : Tile_Construction_Select_DiffStates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:12:31.586913+00:00
-- url     : https://prove2.me/theorems/6d647f53-ab12-4584-b8ab-eb8b6f750067
-- title:
--   Tile.Construction.Select.DiffStates
-- statement:
--   The difference states of the side tables.
--
--   Definition layer of module `Tile.Construction.Select.DiffStates` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/DiffStates.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Select.Select

namespace BFDiffStates

/-- The states from which the side-`1` (or side-`3`) table can reach a row where
it differs from the `BF` table (the rows of states `961`, `2836`), those states
included. -/
def oddSides : List ℕ :=
  [1, 89, 428, 652, 653, 673, 961, 997, 1516, 1976, 1977, 2000, 2021, 2475, 2477, 2642, 2643,
    2836]

/-- The states from which the side-`2` table can reach a row where it differs from
the `BF` table (the rows of state `428`), those states included. -/
def sideTwo : List ℕ := [1, 89, 428, 673, 1516, 2021]

end BFDiffStates

namespace Data

end Data

end Tile.Construction.Select.Select


