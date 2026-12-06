-- Prove2me | Definitions.hex_7d.hex_3f.Def_Tile_Simulation_CanonicalSeedSerialization
-- name    : Tile_Simulation_CanonicalSeedSerialization
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:20:25.292858+00:00
-- url     : https://prove2.me/theorems/7d3f364f-e3c1-4507-be70-00e1ee6c543a
-- title:
--   Tile.Simulation.CanonicalSeedSerialization
-- statement:
--   Canonical finite target-seed serialization.
--
--   Definition layer of module `Tile.Simulation.CanonicalSeedSerialization` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/CanonicalSeedSerialization.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_cb.Def_Tile_Simulation_CanonicalTarget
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
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace CanonicalTargetCode

open ATAM

variable {d : ℕ}

abbrev SeedEntry := PositionCode × ℕ

/-- Fixed total order inherited from the canonical `Primcodable` encoding. -/
def seedEntryLE (a b : SeedEntry) : Prop :=
  Encodable.encode a ≤ Encodable.encode b

instance : DecidableRel seedEntryLE := fun a b => by
  unfold seedEntryLE
  infer_instance

/-- Primitive recursive insertion into the fixed encoding order. -/
def seedEntryInsert (a : SeedEntry) : List SeedEntry → List SeedEntry
  | [] => [a]
  | b :: tail =>
      if seedEntryLE a b then a :: b :: tail
      else b :: seedEntryInsert a tail

/-- Canonical insertion serialization of a literal seed list. -/
def canonicalSeedEntries : List SeedEntry → List SeedEntry
  | [] => []
  | entry :: tail => seedEntryInsert entry (canonicalSeedEntries tail)

/-- Canonical serialization of a code's literal seed entries. -/
def canonicalSeed (code : CanonicalTargetCode d) : List SeedEntry :=
  canonicalSeedEntries code.seed

/-- Replace only the literal target seed syntax. -/
def withSeed (code : CanonicalTargetCode d)
    (seed : List SeedEntry) : CanonicalTargetCode d :=
  { code with seed := seed }

/-- Pair form of literal target-seed replacement. -/
def withSeedPair (input : CanonicalTargetCode d × List SeedEntry) :
    CanonicalTargetCode d :=
  input.1.withSeed input.2

/-- Replace a code's seed by its canonical permutation. -/
def canonicalizeSeed (code : CanonicalTargetCode d) :
    CanonicalTargetCode d :=
  code.withSeed code.canonicalSeed

end CanonicalTargetCode

end Simulation

end Tile


