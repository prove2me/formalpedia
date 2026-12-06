-- Prove2me | Definitions.hex_43.hex_d2.Def_Tile_Checker_FiniteSingletonRouteTranslation
-- name    : Tile_Checker_FiniteSingletonRouteTranslation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:30:49.637793+00:00
-- url     : https://prove2.me/theorems/43d23094-9e80-4c56-9cd5-ab24b91e3401
-- title:
--   Tile.Checker.FiniteSingletonRouteTranslation
-- statement:
--   Static route certificates are invariant under lattice translations. -/.
--
--   Definition layer of module `Tile.Checker.FiniteSingletonRouteTranslation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/FiniteSingletonRouteTranslation.lean

import Definitions.hex_81.hex_f0.Def_Tile_Checker_FiniteSingletonTraceCertificate
import Definitions.hex_00.hex_b2.Def_Tile_Geometry_Position_part2
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def translateMove (v : Position d) (move : PhysicalMove (d := d) (Label := Label)) :
    PhysicalMove (d := d) (Label := Label) := (Position.translate v move.1, move.2)

theorem route_nbr_translate (v p : Position d) (out : Direction d) :
    nbr (Position.translate v p) out = Position.translate v (nbr p out) :=
  Position.translate_commute out.step v p

end Tile.Checker.FiniteSingletonTrace


