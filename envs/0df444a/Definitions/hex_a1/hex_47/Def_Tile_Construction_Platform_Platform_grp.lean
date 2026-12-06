-- Prove2me | Definitions.hex_a1.hex_47.Def_Tile_Construction_Platform_Platform_grp
-- name    : Tile_Construction_Platform_Platform_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T00:43:02.55715+00:00
-- url     : https://prove2.me/theorems/a147c6ce-3c51-4754-86ab-71e981a0e5f4
-- title:
--   Platform.Platform and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Platform.TileNumbering`, `Tile.Construction.Platform.Platform`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Platform/TileNumbering.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Platform/Platform.lean

import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
import Definitions.hex_54.hex_49.Def_Tile_Construction_Platform_ExecutableScale_grp
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.List.Zip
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.System.IO
import Init.Util
import Init.WF
import Lean.Elab.DocString.Builtin
import Mathlib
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
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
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
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.WithBot
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

-- source: Tile.Construction.Platform.TileNumbering
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.TileNumbering

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory

abbrev R5Tile := TileType 3 (GluePort String)

/-- The six physical faces in the frozen external order. -/
def faceDirection (i : Fin 6) : Direction 3 :=
  if i = 0 then ⟨0, .negative⟩
  else if i = 1 then ⟨0, .positive⟩
  else if i = 2 then ⟨1, .negative⟩
  else if i = 3 then ⟨1, .positive⟩
  else if i = 4 then ⟨2, .negative⟩
  else ⟨2, .positive⟩

/-- Every three-dimensional direction occurs at its prescribed external slot. -/
theorem faceDirection_surjective : Function.Surjective faceDirection := by
  rintro ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · exact ⟨0, by simp [faceDirection]⟩
  · exact ⟨1, by simp [faceDirection]⟩
  · exact ⟨2, by simp [faceDirection]⟩
  · exact ⟨3, by simp [faceDirection]⟩
  · exact ⟨4, by simp [faceDirection]⟩
  · exact ⟨5, by simp [faceDirection]⟩

/-- Six-face key, ordered lexicographically in external frozen order. -/
abbrev FaceKey := Πₗ _ : Fin 6, WithBot String

def faceKey (tile : R5Tile) : FaceKey :=
  toLex fun i => tile (faceDirection i)

theorem faceKey_injective : Function.Injective faceKey := by
  intro left right h
  funext direction
  obtain ⟨i, rfl⟩ := faceDirection_surjective direction
  exact congrArg (fun key : FaceKey => key i) h

abbrev tileLE (left right : R5Tile) : Prop := faceKey left ≤ faceKey right

local instance : DecidableRel tileLE := fun left right =>
  inferInstanceAs (Decidable (faceKey left ≤ faceKey right))

local instance : IsTrans R5Tile tileLE :=
  ⟨fun _ _ _ hab hbc => hab.trans hbc⟩

local instance : Std.Antisymm tileLE :=
  ⟨fun _ _ hab hba => faceKey_injective (hab.antisymm hba)⟩

local instance : Std.Total tileLE :=
  ⟨fun left right => le_total (faceKey left) (faceKey right)⟩

/-- The installed R5 inventory: the v7g catalog with the six old terminal-fork keys replaced by the
seam keys in every family (P5 repair S2,
`U4/Tile.Construction.FrameZero.ApexSeamCatalogProduction`). -/
abbrev installedInventory : Tile.Construction.Family.Inventory String :=
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The complete R5 stock, sorted by its six-face key. -/
def tileList : List R5Tile :=
  installedInventory.stock.sort tileLE

theorem tileList_nodup : tileList.Nodup := by
  exact Finset.sort_nodup installedInventory.stock tileLE

theorem mem_tileList_iff (tile : R5Tile) :
    tile ∈ tileList ↔ tile ∈ installedInventory.stock := by
  exact Finset.mem_sort tileLE

/-- The concrete fixed R5 platform. -/
def platform : TilePlatform 3 String :=
  installedInventory.platform glue

/-- Stable explicit runtime numbering of the complete R5 platform. -/
def tileIndex : PlatformTileIndex platform where
  tileCount := tileList.length
  tileOf := tileList.get
  tileOf_mem := by
    intro i
    have hmem : tileList.get i ∈ tileList := List.get_mem _ _
    simpa [platform, Tile.Construction.Family.Inventory.platform] using (mem_tileList_iff _).1 hmem
  tileOf_injective := tileList_nodup.injective_get
  tileOf_surjective := by
    intro tile htile
    have hstock : tile ∈ installedInventory.stock := by
      simpa [platform, Tile.Construction.Family.Inventory.platform] using htile
    exact List.mem_iff_get.1 ((mem_tileList_iff tile).2 hstock)

end Tile.Construction.Platform.TileNumbering



end

end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Exactly the repaired inventory, with the existing native unit glue. -/
def platform : TilePlatform 3 String := starInventory.platform
    Tile.Construction.Platform.TileNumbering.glue

theorem platform_stock : platform.tileSet = starInventory.stock := rfl

/-- The same comparison used by the original platform, exposed directly
so its constructive comparison is available to the finite sort. -/
def tileLE (left right : TileType 3 (GluePort String)) : Prop :=
  Tile.Construction.Platform.TileNumbering.faceKey left ≤
      Tile.Construction.Platform.TileNumbering.faceKey right

local instance tileLEDecidable : DecidableRel tileLE := fun left right =>
  inferInstanceAs (Decidable (Tile.Construction.Platform.TileNumbering.faceKey left ≤
      Tile.Construction.Platform.TileNumbering.faceKey right))

local instance tileLETrans : IsTrans (TileType 3 (GluePort String)) tileLE :=
  ⟨fun _ _ _ hab hbc => hab.trans hbc⟩

local instance tileLEAntisymm : Std.Antisymm tileLE :=
  ⟨fun _ _ hab hba => Tile.Construction.Platform.TileNumbering.faceKey_injective (hab.antisymm hba)⟩

local instance tileLETotal : Std.Total tileLE :=
  ⟨fun left right => le_total (Tile.Construction.Platform.TileNumbering.faceKey left)
      (Tile.Construction.Platform.TileNumbering.faceKey right)⟩

/-- The repaired stock sorted by the unchanged physical six-face key. -/
def tileList : List (TileType 3 (GluePort String)) := starInventory.stock.sort tileLE

theorem tileList_nodup : tileList.Nodup := Finset.sort_nodup _ _

theorem mem_tileList_iff (t : TileType 3 (GluePort String)) :
    t ∈ tileList ↔ t ∈ starInventory.stock := Finset.mem_sort _

/-- New ids name precisely the repaired physical stock in canonical order. -/
def tileIndex : PlatformTileIndex platform where
  tileCount := tileList.length
  tileOf := tileList.get
  tileOf_mem := by
    intro i
    rw [platform_stock]
    exact (mem_tileList_iff _).mp (List.get_mem _ _)
  tileOf_injective := tileList_nodup.injective_get
  tileOf_surjective := by
    intro t ht
    rw [platform_stock] at ht
    exact List.mem_iff_get.mp ((mem_tileList_iff _).mpr ht)

theorem glue_positive (a : String) : 0 < platform.glue.strength a := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.strength a
  exact Nat.zero_lt_one

end Tile.Construction.Platform.Platform



end

end


