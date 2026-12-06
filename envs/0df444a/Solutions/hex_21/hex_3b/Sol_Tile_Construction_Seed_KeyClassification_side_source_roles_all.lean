-- Prove2me | solution 1 for Tile.Construction.Seed.KeyClassification.side_source_roles_all
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:27:29.39699+00:00
-- url     : https://prove2.me/submissions/ede745cb-c8d4-4dff-856f-1f420fbaaafe

import Definitions.hex_0f.hex_e0.Def_Tile_Construction_Seed_KeyClassification
import Theorems.hex_44.hex_e4.Thm_Tile_Construction_Seed_KeyClassification_private_branch_classified
import Theorems.hex_86.hex_f0.Thm_Tile_Construction_Seed_KeyClassification_classA_sourceRole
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
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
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
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Rat.Basic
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
import Init.Ext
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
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
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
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
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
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
import Std.Data.String.ToNat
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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Seed.KeyClassification
section

set_option autoImplicit false

namespace Tile.Construction.Seed.KeyClassification

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Family.SeedTdn12Runtime (SourceRole sourceTile stationCount)

theorem childSlot_index (parent j : Fin 6) (h : j ≠ parent) :
    childSlot parent (childIndex parent j h) = j := by
  by_cases hj : j.val < parent.val
  · apply Fin.ext
    simp [childSlot, childIndex, hj]
  · have hpv : parent.val < j.val := by
      have : j.val ≠ parent.val := by
        intro he
        exact h (Fin.ext he)
      omega
    have hnot : ¬j.val - 1 < parent.val := by omega
    apply Fin.ext
    simp [childSlot, childIndex, hj, hnot]
    omega

theorem direction_surjective : Function.Surjective
    Tile.Construction.Family.Seed.direction := by
  rintro ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- Face conditions construct a source node with the decoded five-bit mask. -/
theorem tile_direction (f : Fin 6 → GluePort String) (j : Fin 6) :
    Tile.Construction.Family.Seed.tile f (Tile.Construction.Family.Seed.direction j) = f j := by
  fin_cases j <;> simp [Tile.Construction.Family.Seed.tile, Tile.Construction.Family.Seed.direction,
    Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
    Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp,
    Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]

theorem node_decode (parent : Fin 6) (t : PhysicalTile 3 String)
    (h : NodeFaces parent t) : Tile.Construction.Family.Seed.node parent (nodeMask parent t) =
        t := by
  funext d
  obtain ⟨j, rfl⟩ := direction_surjective d
  change Tile.Construction.Family.Seed.tile (fun side =>
    if side = parent then Tile.Construction.Family.Seed.bond
                            (Tile.Construction.Family.Seed.oppositeCode parent.val)
    else if Nat.testBit (nodeMask parent t).val
      (if side.val < parent.val then side.val else side.val - 1)
    then Tile.Construction.Family.Seed.bond side.val else none)
        (Tile.Construction.Family.Seed.direction j) = _
  rw [tile_direction]
  by_cases hp : j = parent
  · subst j
    have hh : t (Tile.Construction.Family.Seed.direction parent) =
        Tile.Construction.Family.Seed.bond (Tile.Construction.Family.Seed.oppositeCode
            parent.val) := by
      simpa [NodeFaces] using h parent
    simpa using hh.symm
  · have hj : t (Tile.Construction.Family.Seed.direction j) = none ∨
        t (Tile.Construction.Family.Seed.direction j) = Tile.Construction.Family.Seed.bond
            j.val := by
      simpa [NodeFaces, hp] using h j
    let i := childIndex parent j hp
    have hslot : childSlot parent i = j := childSlot_index parent j hp
    have hidx : (if j.val < parent.val then j.val else j.val - 1) = i.val := by
      simp only [i, childIndex]
      by_cases hlt : j.val < parent.val <;> simp [hlt]
    rw [if_neg hp, hidx]
    have hbit : Nat.testBit (nodeMask parent t).val i.val =
        decide (t (Tile.Construction.Family.Seed.direction (childSlot parent i)) =
          Tile.Construction.Family.Seed.bond (childSlot parent i).val) := by
      simp [nodeMask, Fin.val_ofBits, Nat.testBit_ofBits_lt]
    rw [hbit, hslot]
    rcases hj with he | he
    · simp [he, Tile.Construction.Family.Seed.bond]
    · simp [he]

theorem normalize_bond (k : Nat) :
    (Tile.Construction.Family.Seed.bond k).map Tile.Construction.Family.Seed.normalize =
        Tile.Construction.Family.Seed.bond k := by
  simp only [Tile.Construction.Family.Seed.bond, Option.map_some]
  unfold Tile.Construction.Family.Seed.directionName
  split <;> decide

/-- The source normalization leaves every decoded private node unchanged. -/
theorem node_faces_normalized (parent : Fin 6) (t : PhysicalTile 3 String)
    (h : NodeFaces parent t) :
    Tile.ATAM.GlueLift.liftTile Tile.Construction.Family.Seed.normalize t = t := by
  funext d
  obtain ⟨j, rfl⟩ := direction_surjective d
  change (t (Tile.Construction.Family.Seed.direction j)).map
      Tile.Construction.Family.Seed.normalize =
    t (Tile.Construction.Family.Seed.direction j)
  by_cases hp : j = parent
  · have hj : t (Tile.Construction.Family.Seed.direction j) =
        Tile.Construction.Family.Seed.bond (Tile.Construction.Family.Seed.oppositeCode
            parent.val) := by
      simpa [NodeFaces, hp] using h j
    rw [hj]
    exact normalize_bond _
  · have hj : t (Tile.Construction.Family.Seed.direction j) = none ∨
        t (Tile.Construction.Family.Seed.direction j) = Tile.Construction.Family.Seed.bond
            j.val := by
      simpa [NodeFaces, hp] using h j
    rcases hj with hj | hj
    · rw [hj]
      rfl
    · rw [hj]
      exact normalize_bond _

/-- The decoded node is a source SEED stock member. -/
theorem node_faces_mem (parent : Fin 6) (t : PhysicalTile 3 String)
    (h : NodeFaces parent t) :
    t ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  rw [Tile.Construction.Family.SeedFrozenRoots.seedFamily,
      Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Family.Seed.seedFamily_eq]
  apply Tile.Construction.Family.Family.mem_stock.mpr
  refine ⟨.inl (parent, nodeMask parent t), ?_⟩
  change Tile.ATAM.GlueLift.liftTile Tile.Construction.Family.Seed.normalize
    (Tile.Construction.Family.Seed.node parent (nodeMask parent t)) = t
  rw [node_decode parent t h, node_faces_normalized parent t h]

theorem runtime_of_no_private (t : Tile.Construction.Seed.Columns.PTile)
    (h : ¬PrivateFace t) : RuntimeOnly t := by
  intro d a ha
  obtain ⟨j, rfl⟩ := direction_surjective d
  by_contra hlt
  exact h ⟨j, ⟨a, Nat.lt_of_not_ge hlt⟩, ha⟩

theorem sameFaces_eq {u v : PhysicalTile 3 String}
    (h : SameFaces u v) : u = v := by
  funext d
  obtain ⟨j, rfl⟩ := direction_surjective d
  exact h j

theorem private_shapes_one : ∀ b f l : Bool,
    ((Tile.Construction.Seed.MacroSeedBranch.branchTemplates b f l).filter
      (fun e => decide (PrivateFace e.tile))).Forall (OddPrivateShape 1) := by
  intro b f l
  cases b <;> cases f <;> cases l <;> decide +kernel

theorem private_shapes_three : ∀ b f l : Bool,
    ((Tile.Construction.Seed.MacroSeedBranch.branchTemplates b f l).filter
      (fun e => decide (PrivateFace e.tile))).Forall (OddPrivateShape 3) := by
  intro b f l
  cases b <;> cases f <;> cases l <;> decide +kernel

theorem odd_root_mem (i : Fin 2) :
    Tile.Construction.Family.SeedFrozenRoots.oddRoot i ∈
        Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  rw [Tile.Construction.Family.SeedFrozenRoots.seedFamily,
      Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_right
  rw [Tile.Construction.Family.SeedFrozenRoots.tdnRoots,
      Tile.Construction.Family.Family.stock_ofList]
  fin_cases i <;> simp

/-- Every private branch key in an odd frame is a source SEED node or one
of the two mixed odd roots. The finite certificate checks source face roles;
the final inclusion uses their exact SEED constructor indices. -/
theorem private_branch_classified_odd (k : Fin 4) (hk : k = 1 ∨ k = 3)
    (t : Tile.Construction.Seed.Columns.PTile)
    (ht : t ∈
        Tile.Construction.Seed.Columns.tileSet
        Tile.Construction.Seed.MacroSeedBranch.branchTemplates)
    (hp : ¬RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  have hprivate : PrivateFace t := by
    by_contra hnone
    exact hp (runtime_of_no_private t hnone)
  unfold Tile.Construction.Seed.Columns.tileSet at ht
  rw [List.mem_toFinset] at ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  rcases v with ⟨b, f, l⟩
  have hfiltered :
      ((Tile.Construction.Seed.MacroSeedBranch.branchTemplates b f l).filter
        (fun e => decide (PrivateFace e.tile))).Forall (OddPrivateShape k) := by
    rcases hk with rfl | rfl
    · exact private_shapes_one b f l
    · exact private_shapes_three b f l
  have hs := (List.forall_iff_forall_mem.mp hfiltered) e
    (List.mem_filter.mpr ⟨he, by simpa using hprivate⟩)
  rcases hs with ⟨p, hfaces⟩ | hroot1 | hroot3
  · exact node_faces_mem p _ hfaces
  · change moved k e.tile ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock
    rw [sameFaces_eq hroot1]
    exact odd_root_mem 0
  · change moved k e.tile ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock
    rw [sameFaces_eq hroot3]
    exact odd_root_mem 1

/-- Source node/root classification for private branch keys on every side. -/
theorem private_branch_classified_all (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : t ∈
        Tile.Construction.Seed.Columns.tileSet
        Tile.Construction.Seed.MacroSeedBranch.branchTemplates)
    (hp : ¬RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  fin_cases k
  · exact private_branch_classified 0 (Or.inl rfl) t ht hp
  · exact private_branch_classified_odd 1 (Or.inl rfl) t ht hp
  · exact private_branch_classified 2 (Or.inr rfl) t ht hp
  · exact private_branch_classified_odd 3 (Or.inr rfl) t ht hp

theorem station_base_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ stationBaseRows b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have hpass : (11 : Tile.Construction.Passes.Tdn.Core.Pass) = ⟨11, by decide⟩ := by decide
  refine ⟨.station b ⟨i, ?_⟩, ?_⟩
  · simpa only [stationCount, hpass] using hi
  · simp only [sourceTile, hpass]
    rfl

theorem station_bridge_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ stationBridgeRows b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  simp only [stationBridgeRows, List.mem_append] at hr
  rcases hr with hn | hr
  · unfold stationNorthBridgeRows at hn
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hn
    exact ⟨.stationBridge b .north k, rfl⟩
  · unfold stationReturnBridgeRows at hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨.stationBridge b .returning k, rfl⟩

theorem station_sheared_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ stationShearedRows b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  unfold stationShearedRows at hr
  obtain ⟨m, hm, hrow⟩ := List.mem_flatMap.mp hr
  have hbase : atRow m.1 m.2 ∈ stationBaseRows b :=
    List.mem_map.mpr ⟨m, hm, rfl⟩
  let p : Tile.Construction.Passes.Tdn.Core.Parity := false
  by_cases hn : m.1 = Tile.Construction.Passes.Tdn.Station.outerShift
      (Tile.Construction.Passes.Tdn.Station.northAfter p)
  · have hn' : m.1 =
        Tile.Construction.Passes.Tdn.Station.outerShift
            (Tile.Construction.Passes.Tdn.Station.northAfter false) := hn
    simp only [if_pos hn', List.mem_append] at hrow
    rcases hrow with hb | hs
    · apply station_bridge_row_mem b r
      change r ∈ stationNorthBridgeRows b ++ stationReturnBridgeRows b
      exact List.mem_append.mpr (Or.inl hb)
    · simp only [List.mem_singleton] at hs
      subst r
      exact station_base_row_mem b _ hbase
  · by_cases hret : m.1 =
        Tile.Construction.Passes.Tdn.Station.outerShift
            (Tile.Construction.Passes.Tdn.Station.returnAfter p)
    · have hn' : m.1 ≠
          Tile.Construction.Passes.Tdn.Station.outerShift
              (Tile.Construction.Passes.Tdn.Station.northAfter false) := hn
      have hret' : m.1 =
          Tile.Construction.Passes.Tdn.Station.outerShift
              (Tile.Construction.Passes.Tdn.Station.returnAfter false) := hret
      simp only [if_neg hn', if_pos hret', List.mem_append] at hrow
      rcases hrow with hb | hs
      · apply station_bridge_row_mem b r
        change r ∈ stationNorthBridgeRows b ++ stationReturnBridgeRows b
        exact List.mem_append.mpr (Or.inr hb)
      · simp only [List.mem_singleton] at hs
        subst r
        exact station_base_row_mem b _ hbase
    · have hn' : m.1 ≠
          Tile.Construction.Passes.Tdn.Station.outerShift
              (Tile.Construction.Passes.Tdn.Station.northAfter false) := hn
      have hret' : m.1 ≠
          Tile.Construction.Passes.Tdn.Station.outerShift
              (Tile.Construction.Passes.Tdn.Station.returnAfter false) := hret
      simp only [if_neg hn', if_neg hret', List.nil_append,
        List.mem_singleton] at hrow
      subst r
      exact station_base_row_mem b _ hbase

theorem faceRow_injective {u v : PhysicalTile 3 String}
    (h : faceRow u = faceRow v) : u = v := by
  apply sameFaces_eq
  intro j
  exact congrFun h j

/-- The source copy bit changes station tiles but leaves keyed route entries
identical, including their generated order and parent certificates. -/
theorem classB_route_entries_bit_independent :
    ∀ first last : Bool,
      (Tile.Construction.Seed.MacroSeedBranch.branchTemplates true first last).filter
          (fun e => e.route) =
        (Tile.Construction.Seed.MacroSeedBranch.branchTemplates false first last).filter
          (fun e => e.route) := by
  intro first last
  cases first <;> cases last <;> decide +kernel

/-- The class-B entries in the eight committed templates are exactly the
positioned keyed return-route roles emitted by the source path and shear. -/
theorem classB_source_eq_generated :
    ∀ b first last : Bool,
      classBGenerated b first last = classBSource first last := by
  have hfalse : ∀ first last : Bool,
      classBGeneratedRows false first last = classBSourceRows first last := by
    intro first last
    cases first <;> cases last <;> decide +kernel
  intro b first last
  cases b
  · exact congrArg List.toFinset (hfalse first last)
  · have hbit : classBGenerated true first last =
        classBGenerated false first last := by
      unfold classBGenerated classBGeneratedRows
      rw [classB_route_entries_bit_independent first last]
    rw [hbit]
    exact congrArg List.toFinset (hfalse first last)

theorem routeRow_witness (q : RoutePt) (role : RouteRole) :
    RouteWitness (routeRow q role) := by
  exact ⟨role, rfl⟩

theorem routePathRows_witness (pts : List RoutePt)
    (mk : Fin pts.length → RouteRole) (r : PRow)
    (hr : r ∈ routePathRows pts mk) : RouteWitness r := by
  unfold routePathRows at hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact routeRow_witness pts[i] (mk i)

theorem routeBridgeRows_witness (c : Tile.Construction.Passes.Tdn.Route.Crossing)
    (before after : RoutePt) (r : PRow)
    (hr : r ∈ routeBridgeRows c before after) : RouteWitness r := by
  unfold routeBridgeRows at hr
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨.bridge c k, rfl⟩

theorem routeHeadBridgeRows_witness (r : PRow)
    (hr : r ∈ routeHeadBridgeRows) : RouteWitness r := by
  let pts := Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0
  have h : r ∈ routeBridgeRows .headUp (pts.get ⟨11, by decide⟩)
      (pts.get ⟨12, by decide⟩) := hr
  exact routeBridgeRows_witness .headUp _ _ r h

theorem routeLowerShearedRows_witness (last : Bool) (r : PRow)
    (hr : r ∈ routeLowerShearedRows last) : RouteWitness r := by
  cases last
  · unfold routeLowerShearedRows at hr
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
    rcases List.mem_append.mp hi with hb | hbase
    · by_cases h11 : i.val = 11
      · simp only [if_pos h11] at hb
        exact routeBridgeRows_witness _ _ _ r hb
      · by_cases h36 : i.val = 36
        · simp only [if_neg h11, if_pos h36] at hb
          exact routeBridgeRows_witness _ _ _ r hb
        · simp only [if_neg h11, if_neg h36, List.not_mem_nil] at hb
    · simp only [List.mem_singleton] at hbase
      subst r
      exact routeRow_witness _ _
  · unfold routeLowerShearedRows at hr
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
    rcases List.mem_append.mp hi with hb | hbase
    · by_cases h11 : i.val = 11
      · simp only [if_pos h11] at hb
        exact routeBridgeRows_witness _ _ _ r hb
      · by_cases h36 : i.val = 36
        · simp only [if_neg h11, if_pos h36] at hb
          exact routeBridgeRows_witness _ _ _ r hb
        · simp only [if_neg h11, if_neg h36, List.not_mem_nil] at hb
    · simp only [List.mem_singleton] at hbase
      subst r
      exact routeRow_witness _ _

theorem routeHeadShearedRows_witness (r : PRow)
    (hr : r ∈ routeHeadShearedRows) : RouteWitness r := by
  unfold routeHeadShearedRows at hr
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp hi with hb | hbase
  · by_cases h12 : i.val = 12
    · simp only [if_pos h12] at hb
      exact routeHeadBridgeRows_witness r hb
    · simp only [if_neg h12, List.not_mem_nil] at hb
  · simp only [List.mem_singleton] at hbase
    subst r
    exact routeRow_witness _ _

theorem classB_source_row_witness (first last : Bool) (r : PRow)
    (hr : r ∈ classBSource first last) : RouteWitness r := by
  simp only [classBSource, List.mem_toFinset, classBSourceRows,
    List.mem_reverse, List.mem_append] at hr
  rcases hr with ((((ht | hl) | hw) | hm) | hh)
  · cases last
    · simp at ht
    · simp only [if_true, List.mem_append] at ht
      rcases ht with ht | hf
      · exact routePathRows_witness _ _ r ht
      · simp only [List.mem_singleton] at hf
        subst r
        exact routeRow_witness _ _
  · exact routeLowerShearedRows_witness last r hl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact routeRow_witness _ _
  · simp only [List.mem_singleton] at hm
    subst r
    exact routeRow_witness _ _
  · cases first
    · simp at hh
    · simp only [if_true] at hh
      exact routeHeadShearedRows_witness r hh

/-- Retain the exact keyed-route source role. This importer explicitly uses
the existing `classB_source_eq_generated` certificate, followed by the
constructor-level `classB_source_row_witness`; no new census is introduced. -/
theorem classB_sourceRole (b first last : Bool) (e : Tile.Construction.Seed.Columns.Entry)
    (he : e ∈ Tile.Construction.Seed.MacroSeedBranch.branchTemplates b first last)
    (hroute : e.route = true) :
    ∃ role : SourceRole, mapTile labelName e.tile = sourceTile role := by
  have hfilter : e ∈ (Tile.Construction.Seed.MacroSeedBranch.branchTemplates b first last).filter
      (fun x => x.route) := by
    simpa [hroute] using he
  have hrow : ((e.x, e.y, e.z), faceRow (mapTile labelName e.tile)) ∈
      classBGenerated b first last := by
    unfold classBGenerated
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨e, hfilter, rfl⟩
  rw [classB_source_eq_generated] at hrow
  obtain ⟨role, hfaces⟩ := classB_source_row_witness first last _ hrow
  have heq : mapTile labelName e.tile =
      Tile.Construction.Passes.Tdn.Route.shearedRoleTile ⟨11, by decide⟩ false role :=
    faceRow_injective hfaces.symm
  exact ⟨.route role, heq⟩

/-- A source SEED index witnesses membership without enumerating its stock. -/
theorem seed_index_mem
    (i : Tile.Construction.Family.Seed.rawFamily.Index) (k : Fin 4)
        (t : Tile.Construction.Seed.Columns.PTile)
    (h : ((Tile.Construction.Family.Seed.rawFamily.map
      (Tile.ATAM.GlueLift.liftTile Tile.Construction.Family.Seed.normalize)).gen i) =
      mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  rw [Tile.Construction.Family.SeedFrozenRoots.seedFamily,
      Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Family.Seed.seedFamily_eq]
  exact Tile.Construction.Family.Family.mem_stock.mpr ⟨i, h⟩

/-- Each of the five lane keys has an explicit SEED node index on frame zero.
The indices record parent face and optional child-face mask. -/
theorem lane_zero (t : Tile.Construction.Seed.Columns.PTile) (ht : t ∈ laneTiles) :
    mapTile (runtimeLabel ∘ sideLabel 0) (rotateTile (qt 0) t) ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  simp only [laneTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · apply seed_index_mem (.inl (⟨2, by decide⟩, ⟨4, by decide⟩)) 0
    decide
  · apply seed_index_mem (.inl (⟨2, by decide⟩, ⟨1, by decide⟩)) 0
    decide
  · apply seed_index_mem (.inl (⟨1, by decide⟩, ⟨1, by decide⟩)) 0
    decide
  · apply seed_index_mem (.inl (⟨1, by decide⟩, ⟨16, by decide⟩)) 0
    decide
  · apply seed_index_mem (.inl (⟨4, by decide⟩, ⟨16, by decide⟩)) 0
    decide

/-- The same five lane keys after the source's half turn and private-label
rotation. -/
theorem lane_two (t : Tile.Construction.Seed.Columns.PTile) (ht : t ∈ laneTiles) :
    mapTile (runtimeLabel ∘ sideLabel 2) (rotateTile (qt 2) t) ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  simp only [laneTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · apply seed_index_mem (.inl (⟨3, by decide⟩, ⟨4, by decide⟩)) 2
    decide
  · apply seed_index_mem (.inl (⟨3, by decide⟩, ⟨2, by decide⟩)) 2
    decide
  · apply seed_index_mem (.inl (⟨0, by decide⟩, ⟨1, by decide⟩)) 2
    decide
  · apply seed_index_mem (.inl (⟨0, by decide⟩, ⟨16, by decide⟩)) 2
    decide
  · apply seed_index_mem (.inl (⟨4, by decide⟩, ⟨16, by decide⟩)) 2
    decide

/-- The five odd-frame lane keys are explicit normalized source nodes. -/
theorem lane_one (t : Tile.Construction.Seed.Columns.PTile) (ht : t ∈ laneTiles) :
    mapTile (runtimeLabel ∘ sideLabel 1) (rotateTile (qt 1) t) ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  simp only [laneTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · apply seed_index_mem (.inl (⟨1, by decide⟩, ⟨1, by decide⟩)) 1
    decide +kernel
  · apply seed_index_mem (.inl (⟨1, by decide⟩, ⟨2, by decide⟩)) 1
    decide +kernel
  · apply seed_index_mem (.inl (⟨3, by decide⟩, ⟨4, by decide⟩)) 1
    decide +kernel
  · apply seed_index_mem (.inl (⟨3, by decide⟩, ⟨16, by decide⟩)) 1
    decide +kernel
  · apply seed_index_mem (.inl (⟨4, by decide⟩, ⟨16, by decide⟩)) 1
    decide +kernel

/-- The five odd-frame lane keys are explicit normalized source nodes. -/
theorem lane_three (t : Tile.Construction.Seed.Columns.PTile) (ht : t ∈ laneTiles) :
    mapTile (runtimeLabel ∘ sideLabel 3) (rotateTile (qt 3) t) ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  simp only [laneTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · apply seed_index_mem (.inl (⟨0, by decide⟩, ⟨1, by decide⟩)) 3
    decide +kernel
  · apply seed_index_mem (.inl (⟨0, by decide⟩, ⟨4, by decide⟩)) 3
    decide +kernel
  · apply seed_index_mem (.inl (⟨2, by decide⟩, ⟨4, by decide⟩)) 3
    decide +kernel
  · apply seed_index_mem (.inl (⟨2, by decide⟩, ⟨16, by decide⟩)) 3
    decide +kernel
  · apply seed_index_mem (.inl (⟨4, by decide⟩, ⟨16, by decide⟩)) 3
    decide +kernel

/-- Every lane key is a source SEED node in every frame, with explicit
parent/child-mask witnesses for the five geometric source roles. -/
theorem lane_all_sides (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : t ∈ laneTiles) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock := by
  fin_cases k
  · exact lane_zero t ht
  · exact lane_one t ht
  · exact lane_two t ht
  · exact lane_three t ht

/-- Every runtime template tile has an exact TDN.12/e source-role witness.
The two entry branches retain the existing class-A/class-B generated-row
equality dependencies; no installed stock membership is assumed. -/
theorem runtime_template_sourceRole (t : Tile.Construction.Seed.Columns.PTile)
    (ht : t ∈
        Tile.Construction.Seed.Columns.tileSet
        Tile.Construction.Seed.MacroSeedBranch.branchTemplates)
    (hr : RuntimeOnly t) :
    ∃ role : SourceRole, mapTile labelName t = sourceTile role := by
  unfold Tile.Construction.Seed.Columns.tileSet at ht
  rw [List.mem_toFinset] at ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  rcases v with ⟨b, f, l⟩
  cases hroute : e.route with
  | false => exact classA_sourceRole b f l e he hroute hr
  | true => exact classB_sourceRole b f l e he hroute

/-- Every side key has either its all-frame SEED constructor or its exact
native TDN.12/e runtime role. This is independent of any mask or target code;
installed odd runtime stock inclusion is a separate catalog obligation. -/
theorem side_source_roles_all_proof (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock ∨
      (RuntimeOnly t ∧ ∃ role : SourceRole, mapTile labelName t = sourceTile role) := by
  rcases ht with hlane | hbranch
  · exact Or.inl (lane_all_sides k t hlane)
  · by_cases hr : RuntimeOnly t
    · exact Or.inr ⟨hr, runtime_template_sourceRole t hbranch hr⟩
    · exact Or.inl (private_branch_classified_all k t hbranch hr)

end Tile.Construction.Seed.KeyClassification



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Seed in
open Tile.Construction.Seed.KeyClassification in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSeed in
open Tile.Construction.Seed.MacroSeedValid in
open Tile.Construction.Seed.MacroSeedGlue in
open Tile.Construction.Seed.Inventory in
open Tile.Construction.Family.SeedTdn12Runtime (SourceRole sourceTile stationCount) in
theorem solution :
    ∀ (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t),
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock ∨
      (RuntimeOnly t ∧ ∃ role : SourceRole, mapTile labelName t = sourceTile role) :=
  @Tile.Construction.Seed.KeyClassification.side_source_roles_all_proof
end
