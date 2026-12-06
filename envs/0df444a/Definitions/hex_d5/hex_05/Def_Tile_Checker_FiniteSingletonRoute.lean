-- Prove2me | Definitions.hex_d5.hex_05.Def_Tile_Checker_FiniteSingletonRoute
-- name    : Tile_Checker_FiniteSingletonRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:31:27.11879+00:00
-- url     : https://prove2.me/theorems/d5057702-ba3e-4f6b-b7a5-8e8a6e62c9d8
-- title:
--   Tile.Checker.FiniteSingletonRoute
-- statement:
--   A finite route certificate uses only occupied blockers and future vacancies.
--
--   Definition layer of module `Tile.Checker.FiniteSingletonRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/FiniteSingletonRoute.lean

import Definitions.hex_81.hex_f0.Def_Tile_Checker_FiniteSingletonTraceCertificate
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

/-- Static local geometry and receiver checks for a route.  The occupied set
contains its entry blockers and the already placed route cells. -/
def RouteOK (S : System d Label) (index : PortIndex d Label) :
    Finset (Position d) → List (PhysicalMove (d := d) (Label := Label)) → Prop
  | _, [] => True
  | _, [_] => True
  | occupied, current :: next :: rest =>
      (∃ out, LocalStepOK S index occupied ⟨current, out, next⟩) ∧
        RouteOK S index (insert current.1 occupied) (next :: rest)

end Tile.Checker.FiniteSingletonTrace


