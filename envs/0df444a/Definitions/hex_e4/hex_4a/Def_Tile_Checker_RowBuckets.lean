-- Prove2me | Definitions.hex_e4.hex_4a.Def_Tile_Checker_RowBuckets
-- name    : Tile_Checker_RowBuckets
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:17:15.684915+00:00
-- url     : https://prove2.me/theorems/e44a51c6-b835-48ea-b0aa-03dfda3bbe5d
-- title:
--   Tile.Checker.RowBuckets
-- statement:
--   Receiver buckets computed from the face codes.
--
--   Definition layer of module `Tile.Checker.RowBuckets` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/RowBuckets.lean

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

/-- The positions (counted from `k`) of the entries of `l` equal to `c`, increasing. -/
def codeBucketFrom (c : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | k, a :: as => if a = c then k :: codeBucketFrom c (k + 1) as else codeBucketFrom c (k + 1) as

/-- **The receiver buckets of `codes`**: bucket `c < n` lists the rows `i` with
`codes[i] = c`, increasing. -/
def bucketsOf (codes : Array Nat) (n : Nat) : Array (Array Nat) :=
  ((List.range n).map fun c => (codeBucketFrom c 0 codes.toList).toArray).toArray

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end Tile.Checker.FiniteSingletonTrace


