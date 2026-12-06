-- Prove2me | solution 1 for Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_generator
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:35:55.384951+00:00
-- url     : https://prove2.me/submissions/8d638c4f-ae96-4d4e-9a43-a6216583b0bc

import Definitions.hex_e1.hex_8c.Def_Tile_Construction_Seed_OddRuntimeTransport
import Theorems.hex_21.hex_3b.Thm_Tile_Construction_Seed_KeyClassification_side_source_roles_all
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Init.Core
import Init.Data.BitVec.Basic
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
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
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
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Ord.Basic
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.SizeOf
import Init.System.IO
import Init.Util
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Range
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.F0TaggedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0TaggedCore

open Tile.Checker.FiniteSingletonTrace

theorem stock_plainTagged_image (F : Family String) :
    (plainTagged F).stock =
      F.stock.image (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String)) := by
  exact Tile.Construction.Family.Family.stock_lift (FrameAction.tag0 String) F

theorem mem_plainTagged_iff (F : Family String) (t : PhysicalTile 3 FGlue) :
    t ∈ (plainTagged F).stock ↔
      ∃ s ∈ F.stock,
        Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) s = t := by
  rw [stock_plainTagged_image]
  exact Finset.mem_image

end Tile.Construction.Family.F0TaggedCore



end

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Family.SeedTdn12Runtime
section

set_option autoImplicit false

namespace Tile.Construction.Family.SeedTdn12Runtime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

/-- Every role of E is supplied by its original TDN constructor. This native
inclusion does not assert that the half-turned role has an installed owner. -/
theorem sourceTile_mem_component (r : SourceRole) :
    sourceTile r ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  simp only [Finset.mem_union]
  cases r with
  | station b i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    exact Tile.Construction.Family.Family.mem_stock.mpr
        ⟨⟨((11, false), b), ⟨i.val, by simpa only [stationCount] using i.isLt⟩⟩, rfl⟩
  | stationBridge b c i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_right
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(((11, false), b), c, i), rfl⟩
  | guide i =>
    exact Or.inl (Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr
        ⟨((11, false), i), rfl⟩)))
  | fork =>
    exact Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨(11, false), rfl⟩))
  | route r =>
    exact Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨((11, false), r), rfl⟩)

end Tile.Construction.Family.SeedTdn12Runtime



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem tagged_stock :
    taggedFamily.stock =
      Tile.Construction.Family.F0Four.family.stock ∪ tdnTagged.stock := by
  simp [taggedFamily, Tile.Construction.Family.Family.stock_union]

/-- The runtime image is the rendered standard frame image of the frame-0 tagging. -/
theorem seedRuntimeImage_eq_frame (j : Fin 4) (t : PhysicalTile 3 String) :
    seedRuntimeImage j t = Tile.ATAM.GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile j
        (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) t)) := by
  rw [FrameAction.standard_rotateTile_tag0]
  funext d
  simp only [seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply, Option.map_map]
  rfl

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

/-- Every source role's runtime image is a standard frame-`j` generator. -/
theorem seedRuntimeImage_mem_base (j : Fin 4) (r :
    Tile.Construction.Family.SeedTdn12Runtime.SourceRole) :
    seedRuntimeImage j (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) ∈
        (baseFamily j).stock := by
  rw [mem_stock_baseFamily_iff, seedRuntimeImage_eq_frame]
  refine ⟨_, ?_, rfl⟩
  rw [tagged_stock]
  apply Finset.mem_union_right
  exact (mem_plainTagged_iff _ _).mpr
    ⟨_, Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r, rfl⟩

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Seed.AllFrameStockTransport
section

set_option autoImplicit false

namespace Tile.Construction.Seed.AllFrameStockTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory Tile.Construction.Labels.Inventory

open Tile.Construction.Family.F0TaggedCore

open Tile.Construction.Family.SeedTdn12Runtime (SourceRole sourceTile)

open Tile.Construction.Seed.OddRuntimeTransport (sourceImage)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The catalog/importer compatibility equation: branch `k`'s source image is the
standard frame image of the side `sideIdx k` it serves. -/
theorem seedRuntimeImage_eq_sourceImage (k : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Family.F0.seedRuntimeImage (Tile.Construction.Seed.MacroSeedLane.sideIdx k)
        u = sourceImage k u := by
  fin_cases k <;> rfl

/-- Runtime-only numeric labels acquire tag k without entering the private
SEED relabelling branch. The equality holds on all four frames. -/
theorem runtime_tile_sourceImage (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (hr : RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) =
      sourceImage k (mapTile labelName t) := by
  funext d
  simp only [sourceImage, mapTile, rotateTile, GlueLift.liftTile_apply,
    Option.map_map]
  cases he : t ((qt k).inverse.rotateDirection d) with
  | none => rfl
  | some a =>
    have ha := hr _ a he
    simp [runtimeLabel, sideLabel, Nat.not_lt.mpr ha]

/-- Every transformed source role has its installed F owner, frame `sideIdx k`, on
every side.  This consumes the explicit source-role index inclusion, not a carried stock
premise. -/
theorem odd_sourceImage_mem_inventory (k : Fin 4)
    (r : SourceRole) : sourceImage k (sourceTile r) ∈ r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.f (Tile.Construction.Seed.MacroSeedLane.sideIdx k), ?_⟩
  change sourceImage k (sourceTile r) ∈
    (Tile.Construction.Family.F0.family (Tile.Construction.Seed.MacroSeedLane.sideIdx k)).stock
  rw [← seedRuntimeImage_eq_sourceImage]
  exact Tile.Construction.Family.F0.seedRuntimeImage_mem_base _ r

/-- The exact native source witness supplies all-frame runtime stock. -/
theorem runtime_sourceRole_stock (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (hr : RuntimeOnly t) (r : SourceRole)
    (hrole : mapTile labelName t = sourceTile r) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      r5Inventory.stock := by
  rw [runtime_tile_sourceImage k t hr, hrole]
  exact odd_sourceImage_mem_inventory k r

/-- The original source classification gives old-catalog membership on every
side. Keep this witness independent of the repaired platform. -/
theorem sideKey_mem_old_stock (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      r5Inventory.stock := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
    hs | ⟨hr, r, hrole⟩
  · exact seed_mem_inventory hs
  · exact runtime_sourceRole_stock k t hr r hrole

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory

/-- Every side key has an original-catalog generator on every frame.
The repaired-platform inclusion is proved separately using key preservation. -/
theorem sideKey_generator (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile) (ht : SideKey t) :
    ∃ f, ∃ i : (r5Inventory.family f).Index,
      (r5Inventory.family f).gen i =
        mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) := by
  exact Tile.Construction.Family.Inventory.mem_stock_iff_gen.mp (sideKey_mem_old_stock k t ht)

/-- Productive sides retain original-catalog generator witnesses for any input mask. -/
theorem productiveSideKey_generator_proof (mask : Fin 4 → Bool) :
    ∀ k, mask k = true → ∀ t : Tile.Construction.Seed.Columns.PTile, SideKey t →
      ∃ f, ∃ i : (r5Inventory.family f).Index,
        (r5Inventory.family f).gen i =
          mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) := by
  intro k _ t ht
  exact sideKey_generator k t ht

end Tile.Construction.Seed.AllFrameStockTransport



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Seed in
open Tile.Construction.Seed.AllFrameStockTransport in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Seed.MacroSeedValid in
open Tile.Construction.Seed.MacroSeedGlue in
open Tile.Construction.Seed.Inventory in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Family.F0TaggedCore in
open Tile.Construction.Family.SeedTdn12Runtime (SourceRole sourceTile) in
open Tile.Construction.Seed.OddRuntimeTransport (sourceImage) in
theorem solution :
    ∀ (mask : Fin 4 → Bool),
    ∀ k, mask k = true → ∀ t : Tile.Construction.Seed.Columns.PTile, SideKey t →
      ∃ f, ∃ i : (r5Inventory.family f).Index,
        (r5Inventory.family f).gen i =
          mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) :=
  @Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_generator_proof
end
