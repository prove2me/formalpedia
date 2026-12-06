-- Prove2me | Definitions.hex_b5.hex_df.Def_Tile_Construction_FrameZero_ApexSeamCatalog
-- name    : Tile_Construction_FrameZero_ApexSeamCatalog
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:19:21.063623+00:00
-- url     : https://prove2.me/theorems/b5df83cd-221d-4cc3-8fe7-9d80bafff88d
-- title:
--   Tile.Construction.FrameZero.ApexSeamCatalog
-- statement:
--   P5 production repair, slice S2: aggregate physical-key replacement.
--
--   Definition layer of module `Tile.Construction.FrameZero.ApexSeamCatalog` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ApexSeamCatalog.lean

import Definitions.hex_a5.hex_28.Def_Tile_Construction_FrameZero_Base_grp
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem oldFork_ne_cross (j k : Fin 4) (p q : Bool) (h : j ≠ k) :
    oldFork j p ≠ oldFork k q := by
  fin_cases j <;> fin_cases k <;> cases p <;> cases q
  all_goals first | exact absurd rfl h | decide +kernel

theorem seamFork_ne_oldFork_cross (j k : Fin 4) (p q : Bool) (h : j ≠ k) :
    seamFork j p ≠ oldFork k q := by
  fin_cases j <;> fin_cases k <;> cases p <;> cases q
  all_goals first | exact absurd rfl h | decide +kernel

theorem seamRepair_oldFork_cross (j k : Fin 4) (p : Bool) (h : j ≠ k) :
    seamRepair k (oldFork j p) = oldFork j p :=
  seamRepair_of_ne k _ (oldFork_ne_cross j k p true h) (oldFork_ne_cross j k p false h)

theorem seamRepair_seamFork_cross (j k : Fin 4) (p : Bool) (h : j ≠ k) :
    seamRepair k (seamFork j p) = seamFork j p :=
  seamRepair_of_ne k _ (seamFork_ne_oldFork_cross j k p true h)
    (seamFork_ne_oldFork_cross j k p false h)

/-- **Aggregate physical-key replacement.** Frame 2 needs no step, since `seamRepair 2 = id`. -/
def seamRepairAll (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  seamRepair 0 (seamRepair 1 (seamRepair 3 t))

theorem seamRepairAll_oldFork (j : Fin 4) (p : Bool) :
    seamRepairAll (oldFork j p) = seamFork j p := by
  unfold seamRepairAll
  by_cases h3 : j = 3
  · subst h3
    rw [seamRepair_oldFork, seamRepair_seamFork_cross 3 1 p (by decide),
      seamRepair_seamFork_cross 3 0 p (by decide)]
  · rw [seamRepair_oldFork_cross j 3 p h3]
    by_cases h1 : j = 1
    · subst h1
      rw [seamRepair_oldFork, seamRepair_seamFork_cross 1 0 p (by decide)]
    · rw [seamRepair_oldFork_cross j 1 p h1]
      by_cases h0 : j = 0
      · subst h0
        rw [seamRepair_oldFork]
      · rw [seamRepair_oldFork_cross j 0 p h0]
        have h2 : j = 2 := by
          revert h3 h1 h0
          fin_cases j <;> decide
        subst h2
        exact (seamFork_two p).symm

theorem ne_oldFork_of_not_delete6 (t : PhysicalTile 3 String) (h : ¬ Delete6 t)
    (j : Fin 4) (p : Bool) (hj : j ≠ 2) : t ≠ oldFork j p := by
  rintro rfl
  exact h ((delete6_oldFork_iff j p).mpr hj)

theorem seamRepairAll_of_not_delete6 (t : PhysicalTile 3 String) (h : ¬ Delete6 t) :
    seamRepairAll t = t := by
  have hne := ne_oldFork_of_not_delete6 t h
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true (by decide)) (hne 3 false (by decide)),
    seamRepair_of_ne 1 t (hne 1 true (by decide)) (hne 1 false (by decide)),
    seamRepair_of_ne 0 t (hne 0 true (by decide)) (hne 0 false (by decide))]

/-- The six old keys are exactly the old forks outside frame two. -/
theorem delete6_iff (t : PhysicalTile 3 String) :
    Delete6 t ↔ ∃ j p, j ≠ 2 ∧ t = oldFork j p := by
  constructor
  · rintro ⟨s, p, hs, rfl⟩
    refine ⟨s + 2, p, ?_, rfl⟩
    revert hs
    fin_cases s <;> decide
  · rintro ⟨j, p, hj, rfl⟩
    exact (delete6_oldFork_iff j p).mpr hj

/-- Apply one tile map to every family of an inventory, keeping the family names. -/
def mapInventory (φ : PhysicalTile 3 String → PhysicalTile 3 String)
    (I : Tile.Construction.Family.Inventory String) :
    Tile.Construction.Family.Inventory String where
  Fam := I.Fam
  family f := (I.family f).map φ

theorem stock_mapInventory (φ : PhysicalTile 3 String → PhysicalTile 3 String)
    (I : Tile.Construction.Family.Inventory String) : (mapInventory φ I).stock =
        I.stock.image φ := by
  ext t
  rw [Tile.Construction.Family.Inventory.mem_stock, Finset.mem_image]
  constructor
  · rintro ⟨f, hf⟩
    change t ∈ ((I.family f).map φ).stock at hf
    rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image] at hf
    obtain ⟨u, hu, rfl⟩ := hf
    exact ⟨u, Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f, hu⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨f, hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hu
    refine ⟨f, ?_⟩
    change φ u ∈ ((I.family f).map φ).stock
    rw [Tile.Construction.Family.Family.stock_map]
    exact Finset.mem_image_of_mem φ hf

/-- **The whole-catalog stock equation.** If the six old keys were installed, the repaired stock
is the old stock without them, plus the six seam keys. -/
theorem mem_seamStock_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).stock ↔
      (t ∈ I.stock ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p := by
  rw [stock_mapInventory, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases hd : Delete6 u
    · obtain ⟨j, p, hj, rfl⟩ := (delete6_iff u).mp hd
      exact Or.inr ⟨j, p, hj, seamRepairAll_oldFork j p⟩
    · rw [seamRepairAll_of_not_delete6 u hd]
      exact Or.inl ⟨hu, hd⟩
  · rintro (⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩)
    · exact ⟨t, ht, seamRepairAll_of_not_delete6 t hd⟩
    · exact ⟨oldFork j p, hold j p hj, seamRepairAll_oldFork j p⟩

end Tile.Construction.FrameZero.ApexSeamRepair


