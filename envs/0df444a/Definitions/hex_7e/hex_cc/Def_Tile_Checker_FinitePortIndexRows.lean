-- Prove2me | Definitions.hex_7e.hex_cc.Def_Tile_Checker_FinitePortIndexRows
-- name    : Tile_Checker_FinitePortIndexRows
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:31:32.70289+00:00
-- url     : https://prove2.me/theorems/7eccdf7b-2fcc-45c2-a52e-d2b3172772bf
-- title:
--   Tile.Checker.FinitePortIndexRows
-- statement:
--   Linear numeric certificates for receiver buckets.  Every bucket member.
--
--   Definition layer of module `Tile.Checker.FinitePortIndexRows` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/FinitePortIndexRows.lean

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

def indexBucket (buckets : Array (Array Nat)) (code : Nat) : Array Nat :=
  (buckets[code]?).getD #[]

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A receiver fibre expressed as a list of raw inventory indices. -/
def rowBucketFiber (decode : Nat → PhysicalTile (d := d) (Label := Label))
    (encode : GluePort Label → Nat) (buckets : Array (Array Nat))
    (port : GluePort Label) : Finset (PhysicalTile (d := d) (Label := Label)) :=
  ((indexBucket buckets (encode port)).toList.map decode).toFinset

end Tile.Checker.FiniteSingletonTrace


