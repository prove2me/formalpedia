-- Prove2me | Definitions.hex_f0.hex_6c.Def_Tile_Construction_Select_BF1oSelect
-- name    : Tile_Construction_Select_BF1oSelect
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:06:28.653204+00:00
-- url     : https://prove2.me/theorems/f06c8f29-d5c4-4607-b565-048b5395da5b
-- title:
--   Tile.Construction.Select.BF1oSelect
-- statement:
--   The SELECT pass on the BF1o table (side `d = 1`, parity `o`).
--
--   Definition layer of module `Tile.Construction.Select.BF1oSelect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF1oSelect.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_17.hex_6e.Def_Tile_Construction_Select_TakeRealized_grp
import Init.Core
import Init.Data.List.Basic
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

namespace Tile.Construction.Select.Select.BF1o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The SELECT code table with (phase, signature) keys. -/
def selCodeS : SelCode := selCode.map fun x => ((x.1, x.2.1), x.2.2)

theorem sel_start : selStart < data.n := by decide +kernel

end Tile.Construction.Select.Select.BF1o


