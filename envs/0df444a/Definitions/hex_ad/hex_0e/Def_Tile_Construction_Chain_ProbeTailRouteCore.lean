-- Prove2me | Definitions.hex_ad.hex_0e.Def_Tile_Construction_Chain_ProbeTailRouteCore
-- name    : Tile_Construction_Chain_ProbeTailRouteCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:31:15.422513+00:00
-- url     : https://prove2.me/theorems/ad0e0cfd-ef05-4493-895a-d1af0f8cc235
-- title:
--   Tile.Construction.Chain.ProbeTailRouteCore
-- statement:
--   Route certificates from a receiver decoder (P5T, step 4, generic part).
--
--   Definition layer of module `Tile.Construction.Chain.ProbeTailRouteCore` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/ProbeTailRouteCore.lean

import Definitions.hex_81.hex_f0.Def_Tile_Checker_FiniteSingletonTraceCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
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

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailRouteCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {L : Type} [DecidableEq L]

/-- A receiver decoder is consistent on a stock: a stock tile carrying `l` on face `f` is the
decoded tile, unless the decoder declines `(f, l)`. -/
def DecoderOK (T : Finset (PhysicalTile 3 L)) (D : Direction 3 → L → Option (PhysicalTile 3 L)) :
    Prop :=
  ∀ x ∈ T, ∀ f l, x f = some l → D f l = none ∨ D f l = some x

end Tile.Construction.Chain.ProbeTailRouteCore


