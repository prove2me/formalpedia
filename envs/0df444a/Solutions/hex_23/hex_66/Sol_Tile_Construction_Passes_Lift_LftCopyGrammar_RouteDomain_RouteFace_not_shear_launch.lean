-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.RouteFace_not_shear_launch
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:33:38.311028+00:00
-- url     : https://prove2.me/submissions/882de0db-0acd-4363-ab0d-774b1b8892f9

import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp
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
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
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
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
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
import Init.Data.Vector.Basic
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
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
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
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
import Lean
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.PaintLiftRaw
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN)

open Tile.Construction.Passes.Out.BtermLiftJ (P dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR spellWR baseR spellR txR TR LoR WR HR routeR tailPieceR tailForkTileR lowerPieceR westPieceR westTileR middleForkTileR headPieceR TB LoB WB HB Low)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- **The five raw blocks are clean** (no shear or missing label), kernel-checked. -/
theorem clean_blocks :
    TBr.all (fun m => cleanTile m.2) = true ∧ (LoBr true).all (fun m => cleanTile m.2) = true ∧
    (LoBr false).all (fun m => cleanTile m.2) = true ∧ WR.all (fun m => cleanTile m.2) = true ∧
    headPieceR.all (fun m => cleanTile m.2) = true := by
  decide

/-- **The launch label occurs only on the head's last tile, on `+z`**, kernel-checked. -/
theorem launch_blocks :
    TBr.all (fun m => noLaunch m.2) = true ∧ (LoBr true).all (fun m => noLaunch m.2) = true ∧
    (LoBr false).all (fun m => noLaunch m.2) = true ∧ WR.all (fun m => noLaunch m.2) = true ∧
    headPieceR.dropLast.all (fun m => noLaunch m.2) = true ∧
    headPieceR.getLast?.all (fun m => launchZp m.2) = true := by
  decide

theorem headPieceR_ne : headPieceR ≠ [] := by
  intro h
  have : headPieceR.length = 0 := by rw [h]; rfl
  exact absurd this (by decide)

theorem last_launchZp : launchZp (headPieceR.getLast headPieceR_ne).2 = true := by
  have h := launch_blocks.2.2.2.2.2
  rw [List.getLast?_eq_some_getLast headPieceR_ne, Option.all_some] at h
  exact h

end

end Tile.Construction.Passes.Lift.PaintLiftRaw



end

-- source: Tile.Construction.Passes.Lift.Lft1RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR inLabR spellR routeR txR TR LoR WR HR luE)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

theorem annotateR_mem : ∀ (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    ∀ en ∈ annotateR pr L, ∃ m ∈ L, en.t = m.2
  | _, [], en, hen => by simp [annotateR] at hen
  | pr, a :: rest, en, hen => by
    rcases List.mem_cons.mp hen with rfl | hen
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨m, hm, he⟩ := annotateR_mem _ rest en hen
      exact ⟨m, List.mem_cons_of_mem _ hm, he⟩

end Tile.Construction.Passes.Lift.Lft1RouteOrient



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp clean_blocks launch_blocks TBr LoBr)

open Tile.Construction.Passes.Out.BtermLiftJ (mem_dirs)

theorem allGood_cons {m : MoveR} {xs : List MoveR} :
    AllGood (m :: xs) ↔ TileGood m.2 ∧ AllGood xs := by simp [AllGood]

theorem allGood_append {xs ys : List MoveR} :
    AllGood (xs ++ ys) ↔ AllGood xs ∧ AllGood ys := by
  simp only [AllGood, List.mem_append]
  exact ⟨fun h => ⟨fun m hm => h m (.inl hm), fun m hm => h m (.inr hm)⟩,
    fun h m hm => hm.elim (h.1 m) (h.2 m)⟩

theorem rawGood_cons {m : MoveR} {xs : List MoveR} :
    RawGood (m :: xs) ↔ (YNoLaunch m.2 ∧ TileGood m.2) ∧ RawGood xs := by
  simp [RawGood]

theorem getD_ne_launch (o : Option LR) (ho : o ≠ some .launch) :
    o.getD .missing ≠ .launch := by
  cases o with
  | none => intro h; cases h
  | some l => intro h; exact ho (congrArg some h)

theorem crossed_ne_launch (m : MoveR) (hm : YNoLaunch m.2) (up : Bool) :
    crossedGlueR m up ≠ .launch := by
  cases up
  · exact getD_ne_launch _ hm.2
  · exact getD_ne_launch _ hm.1

theorem setFace_good (t : PhysicalTile 3 LR) (d : Direction 3) (g : Option LR)
    (ht : TileGood t) (hg : ∀ l, g = some l → GoodLabel l) :
    TileGood (setFaceR t d g) := by
  intro e l h
  simp only [setFaceR] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

theorem bridgeTile_good (g : LR) (up : Bool) (k : Fin 7) (hg : g ≠ .launch) :
    TileGood (bridgeTileR g up k) := by
  intro e l h
  simp only [bridgeTileR] at h
  split_ifs at h <;> cases h <;> exact hg

theorem bridgeMoves_good (a b : MoveR) (g : LR) (up : Bool) (hg : g ≠ .launch) :
    AllGood (bridgeMovesR a b g up) := by
  intro m hm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
  exact bridgeTile_good g up k hg

theorem beforeBridge_good (a : MoveR) (g : LR) (up : Bool)
    (ha : TileGood a.2) (hg : g ≠ .launch) :
    TileGood (beforeBridgeR a g up).2 :=
  setFace_good _ _ _ ha (by rintro l ⟨⟩; exact hg)

theorem afterBridge_good (a : MoveR) (g : LR) (up : Bool)
    (ha : TileGood a.2) (hg : g ≠ .launch) :
    TileGood (afterBridgeR a g up).2 :=
  setFace_good _ _ _ (setFace_good _ _ _ ha (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hg)

theorem shearGo_good (oldPrev shiftedPrev : MoveR) (xs : List MoveR)
    (hraw : YNoLaunch oldPrev.2) (hprev : TileGood shiftedPrev.2)
    (hxs : RawGood xs) : AllGood (shearGoR oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGoR, AllGood] using hprev
  | cons cur rest ih =>
    rw [rawGood_cons] at hxs
    have hnext : TileGood (shiftedR cur).2 := hxs.1.2
    have hup := crossed_ne_launch oldPrev hraw true
    have hdown := crossed_ne_launch oldPrev hraw false
    simp only [shearGoR]
    split
    · rw [allGood_append, allGood_cons]
      exact ⟨⟨beforeBridge_good _ _ _ hprev hup, bridgeMoves_good _ _ _ _ hup⟩,
        ih _ _ hxs.1.1 (afterBridge_good _ _ _ hnext hup) hxs.2⟩
    · split
      · rw [allGood_append, allGood_cons]
        exact ⟨⟨beforeBridge_good _ _ _ hprev hdown, bridgeMoves_good _ _ _ _ hdown⟩,
          ih _ _ hxs.1.1 (afterBridge_good _ _ _ hnext hdown) hxs.2⟩
      · rw [allGood_cons]
        exact ⟨hprev, ih _ _ hxs.1.1 hnext hxs.2⟩

theorem shearMoves_good (xs : List MoveR) (hxs : RawGood xs) :
    AllGood (shearMovesR xs) := by
  cases xs with
  | nil => simp [shearMovesR, AllGood]
  | cons first rest =>
    rw [rawGood_cons] at hxs
    exact shearGo_good _ _ _ hxs.1.1 hxs.1.2 hxs.2

theorem clean_tile_good (t : PhysicalTile 3 LR) (ht : cleanTile t = true) :
    TileGood t := by
  intro e l he
  have h := List.all_eq_true.mp ht e (mem_dirs e)
  simp only [he, Option.all_some] at h
  cases l with
  | shear l k => simp [cleanL] at h
  | _ => trivial

theorem noLaunch_y (t : PhysicalTile 3 LR) (ht : noLaunch t = true) :
    YNoLaunch t := by
  exact ⟨of_decide_eq_true (List.all_eq_true.mp ht yp (mem_dirs yp)),
    of_decide_eq_true (List.all_eq_true.mp ht ym (mem_dirs ym))⟩

theorem launchZp_y (t : PhysicalTile 3 LR) (ht : launchZp t = true) :
    YNoLaunch t := by
  have hp := of_decide_eq_true (List.all_eq_true.mp ht yp (mem_dirs yp))
  have hm := of_decide_eq_true (List.all_eq_true.mp ht ym (mem_dirs ym))
  exact ⟨fun h => (by decide : yp ≠ zp) (hp.mp h),
    fun h => (by decide : ym ≠ zp) (hm.mp h)⟩

theorem raw_of_clean_noLaunch (xs : List MoveR)
    (hc : xs.all (fun m => cleanTile m.2) = true)
    (hn : xs.all (fun m => noLaunch m.2) = true) : RawGood xs := by
  intro m hm
  exact ⟨noLaunch_y _ (List.all_eq_true.mp hn m hm),
    clean_tile_good _ (List.all_eq_true.mp hc m hm)⟩

theorem rawT_good : RawGood TBr :=
  raw_of_clean_noLaunch _ clean_blocks.1 launch_blocks.1

theorem rawLo_good (first : Bool) : RawGood (LoBr first) := by
  cases first
  · exact raw_of_clean_noLaunch _ clean_blocks.2.2.1 launch_blocks.2.2.1
  · exact raw_of_clean_noLaunch _ clean_blocks.2.1 launch_blocks.2.1

theorem rawW_good : RawGood WR :=
  raw_of_clean_noLaunch _ clean_blocks.2.2.2.1 launch_blocks.2.2.2.1

theorem rawH_good : RawGood headPieceR := by
  intro m hm
  refine ⟨?_, clean_tile_good _ (List.all_eq_true.mp clean_blocks.2.2.2.2 m hm)⟩
  have hs : headPieceR.dropLast ++
      [headPieceR.getLast Tile.Construction.Passes.Lift.PaintLiftRaw.headPieceR_ne] =
          headPieceR := by
    simp only [List.dropLast_append_getLast]
  rw [← hs] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact noLaunch_y _ (List.all_eq_true.mp launch_blocks.2.2.2.2.1 m hm)
  · have he := List.mem_singleton.mp hm
    rw [he]
    exact launchZp_y _ Tile.Construction.Passes.Lift.PaintLiftRaw.last_launchZp

theorem allE_good (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ allE) :
    TileGood en.t := by
  simp only [allE, List.mem_append, List.mem_singleton] at hen
  rcases hen with ((((hen | hen) | hen) | hen) | hen) | hen
  · obtain ⟨m, hm, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en hen
    rw [he]
    exact shearMoves_good TBr rawT_good m hm
  · obtain ⟨m, hm, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en hen
    rw [he]
    exact shearMoves_good (LoBr true) (rawLo_good true) m hm
  · obtain ⟨m, hm, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en hen
    rw [he]
    exact shearMoves_good (LoBr false) (rawLo_good false) m hm
  · obtain ⟨m, hm, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en hen
    rw [he]
    exact (rawW_good m hm).2
  · obtain ⟨m, hm, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en hen
    rw [he]
    exact shearMoves_good headPieceR rawH_good m hm
  · subst en
    intro e l hl
    change (if e = zm then some LR.launch else none) = some l at hl
    split_ifs at hl <;> cases hl
    trivial

theorem RouteFace_not_shear_launch_proof (n : Nat) :
    ¬ RouteFace (.shear .launch n) := by
  rintro ⟨en, hen, e, he⟩
  exact (allE_good en hen e (.shear .launch n) he) rfl

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

attribute [local irreducible] Old

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

end Tile.Construction.Passes.Lift.LftCopyGrammar



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.LftCopyGrammar in
open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1J (LL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn) in
open Tile.Construction.Labels.ReplaceChunks (concat render Chunk) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR) in
open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp TBr LoBr) in
theorem solution :
    ∀ (n : Nat),
    ¬ RouteFace (.shear .launch n) :=
  @Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.RouteFace_not_shear_launch_proof
end
