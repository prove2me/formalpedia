-- Prove2me | Definitions.hex_3d.hex_c1.Def_Tile_Construction_Passes_Fup_RestrictCodeCore
-- name    : Tile_Construction_Passes_Fup_RestrictCodeCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:26:08.245832+00:00
-- url     : https://prove2.me/theorems/3dc10460-53e1-456f-a3bd-10922dd74bef
-- title:
--   Tile.Construction.Passes.Fup.RestrictCodeCore
-- statement:
--   A numeric row anchor read directly from one generated FUP tile row. -/.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.RestrictCodeCore` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/RestrictCodeCore.lean

import Definitions.hex_c0.hex_fb.Def_Tile_Construction_Passes_Fup_RowType
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RestrictCodeCore

open Tile.Construction.Passes.Fup.PieceGenerated

/-- The first nonblank face code in a fixed order, tagged by its face.  The
source-bound codebook separately proves that these anchors distinguish rows. -/
def anchorCode (r : TileRow) : Nat :=
  if r.ymCode != 0 then r.ymCode
  else if r.ypCode != 0 then 7889 + r.ypCode
  else if r.zmCode != 0 then 2 * 7889 + r.zmCode
  else if r.zpCode != 0 then 3 * 7889 + r.zpCode
  else if r.xmCode != 0 then 4 * 7889 + r.xmCode
  else 5 * 7889 + r.xpCode

end Tile.Construction.Passes.Fup.RestrictCodeCore


