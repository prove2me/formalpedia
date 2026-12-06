-- Prove2me | Definitions.hex_b0.hex_bd.Def_Tile_Construction_Family_FamNativeSelected2Even
-- name    : Tile_Construction_Family_FamNativeSelected2Even
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:08:29.429307+00:00
-- url     : https://prove2.me/theorems/b0bd4697-7564-4b17-a19e-c97c014ac2a1
-- title:
--   Tile.Construction.Family.FamNativeSelected2Even
-- statement:
--   The even SELECT tables of the installed sides.
--
--   Definition layer of module `Tile.Construction.Family.FamNativeSelected2Even` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FamNativeSelected2Even.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_3a.hex_8a.Def_Tile_Construction_Select_BF2eSelect_part2
import Definitions.hex_ea.hex_2d.Def_Tile_Construction_Select_BF3eSelect_part2
import Definitions.hex_12.hex_19.Def_Tile_Construction_Select_BF1eSelect_part2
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

namespace Tile.Construction.Family.FamNativeSelected2

/-- The even SELECT table of installed side `d` (`Tile.Construction.Family.Select.evenData d`). -/
def evenTable : Fin 4 → Tile.Construction.Select.Select.BFSelectTable
  | 0 => Tile.Construction.Select.Select.BF.selTable
  | 1 => Tile.Construction.Select.Select.BF1e.selTable
  | 2 => Tile.Construction.Select.Select.BF2e.selTable
  | 3 => Tile.Construction.Select.Select.BF3e.selTable

end Tile.Construction.Family.FamNativeSelected2


