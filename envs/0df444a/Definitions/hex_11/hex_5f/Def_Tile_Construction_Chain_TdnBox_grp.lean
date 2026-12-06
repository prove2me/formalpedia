-- Prove2me | Definitions.hex_11.hex_5f.Def_Tile_Construction_Chain_TdnBox_grp
-- name    : Tile_Construction_Chain_TdnBox_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:39:37.669011+00:00
-- url     : https://prove2.me/theorems/115f0e6f-fab4-410f-b364-0ea8b8fb216b
-- title:
--   Chain.TdnBox and 4 more modules
-- statement:
--   Definition layer of 5 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Chain.Platform`, `Tile.Construction.Chain.SepXBoxes`, `Tile.Construction.Chain.ShearRule`, `Tile.Construction.Chain.Word`, `Tile.Construction.Chain.TdnBox`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Platform.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/SepXBoxes.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/ShearRule.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Word.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/TdnBox.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_1d.hex_3d.Def_Tile_Construction_Chain_MarkedCounter
import Definitions.hex_0e.hex_c4.Def_Tile_Construction_Passes_Tdn_KCells
import Definitions.hex_ab.hex_d5.Def_Tile_Geometry_SegmentBoxes
import Definitions.hex_b2.hex_77.Def_Tile_Construction_Model_Scale
import Definitions.hex_4b.hex_ad.Def_Tile_Construction_Passes_Out_CarriedWord
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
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
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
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
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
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
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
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
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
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
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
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
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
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
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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

-- source: Tile.Construction.Chain.Platform
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation

/-- The literal stems of the seed and DROP blocks of the Z10B source base. -/
def SD : List String :=
  ["c43-word-", "DRP7_Q6SER_PRIVATE:", "c43-r1-DRP7:", "DRP7:", "c43-r1-B0:", "c43-r1-north["]

section Drop

end Drop

end Tile.Construction.Chain.Platform



end

-- source: Tile.Construction.Chain.SepXBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.Checker.SegmentBoxes (Box Cover colClashB sepAllB cornerBoxes segBox)

/-- Add a box unless it is already present. -/
def addNewBox (acc : List Box) (B : Box) : List Box := if B ∈ acc then acc else B :: acc

/-- The boxes of `L`, each once. -/
def boxUnion (L : List Box) : List Box := L.foldl addNewBox []

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.ShearRule
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ShearRule

open Tile.Construction.Passes.Tdn.TDNKGenerated

open Tile.Construction.Passes.Tdn.TDNKGenerated.Rule (TCell storeX startY storeY guideTail)

/-- The turning points of the station of parity `p`, read bit `b`, written bit `w`, sheared
by `dz`. -/
def stationTurnsD (dz : ℤ) (p b w : Bool) : List TCell :=
  let x₀ := storeX p
  let ys := startY b
  let top := storeY w + 1
  let r : ℤ := if b then 2 else 0
  ([(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, r, 0), (1, r, 0), (1, ys, 0),
    (x₀, ys, 0), (x₀, ys, 2), (x₀, 13, 2), (x₀, 13, 2 + dz), (x₀, top, 2 + dz)] : List TCell) ++
  (if p then
    ([(-1, top, 1 + dz), (2, top, 1 + dz), (2, top, dz), (4, top, dz), (4, top, 3 + dz),
      (4, 20, 3 + dz), (5, 20, 3 + dz), (5, 12, 3 + dz), (5, 12, 3), (5, 1, 3),
      (5, 1, 0)] : List TCell)
  else
    ([(2, top, 2 + dz), (2, top, dz), (3, top, dz)] : List TCell) ++
      (if w then ([(3, 19, dz)] : List TCell) else []) ++
      ([(3, 19, 3 + dz), (3, 12, 3 + dz), (3, 12, 3), (3, 1, 3), (3, 1, 0)] : List TCell)) ++
  guideTail

/-- The turning points of a return segment whose lower path starts at `x`, sheared by `dz`
(`east`: the first segment); it ends at the fork `(x - 32, 8, 5)`. -/
def segTurnsD (x dz : ℤ) (east : Bool) : List TCell :=
  let y : ℤ := if east then 18 else 19
  let za : ℤ := if east then 1 else 0
  let xb : ℤ := if east then x + 1 else x
  [(x, 8, 4), (x, 9, 4), (x - 1, 9, 4), (x - 1, 9, 9), (x - 1, 13, 9), (x - 1, 13, 9 + dz),
   (x - 1, y, 9 + dz), (x - 1, y, za + dz), (xb, y, za + dz), (xb, y, -1 + dz),
   (x - 1, y, -1 + dz), (x - 1, 12, -1 + dz), (x - 1, 12, -1), (x - 1, 8, -1), (x - 1, 8, 5),
   (x - 32, 8, 5)]

/-- The turning points of the head starting at `x`, sheared by `dz`; the last is the gate. -/
def headTurnsD (x dz : ℤ) : List TCell :=
  [(x, 8, 6), (x - 2, 8, 6), (x - 2, 8, 11), (x - 2, 13, 11), (x - 2, 13, 11 + dz),
   (x - 2, 24, 11 + dz), (x - 2, 24, 4 + dz), (x - 2, 25, 4 + dz), (x + 2, 25, 4 + dz),
   (x + 2, 25, -1 + dz), (x, 25, -1 + dz), (x, 18, -1 + dz), (x, 18, dz)]

end Tile.Construction.Chain.ShearRule



end

-- source: Tile.Construction.Chain.Word
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Word

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Chain.MarkedCounter (Stage)

open Tile.Construction.Chain.MarkedCounter.V2

/-- The row after the counter block: `S · B0 · records · S · P · S · E`. -/
def tailSyms (c : Content) (mk : Marks) : List Sym :=
  Sym.S false :: (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) ::
    recsFrom c mk 1 c.n) ++ postSyms c

theorem render_eq (c : Content) (mk : Marks) :
    render c mk = [Sym.D c.dig.1, Sym.D c.dig.2] ++ cbSyms mk.sstar 0 c.cb ++ tailSyms c mk := by
  simp [render, preSyms, tailSyms]

theorem recsFrom_sstar (c : Content) (mk : Marks) (x : Option ℕ) :
    ∀ (k r : ℕ), recsFrom c { mk with sstar := x } r k = recsFrom c mk r k
  | 0, _ => rfl
  | k + 1, r => by simp only [recsFrom, recsFrom_sstar c mk x k (r + 1)]; rfl

/-- A counter with its working digits spent (pristine kept). -/
def zeroW (s : Stage) : Stage := s.map fun x => (x.1, false)

/-- The counter block with the working digits of stages `lo ‥ hi` spent. -/
def spend (lo hi : ℕ) (ss : List Stage) : List Stage :=
  ss.mapIdx fun j s => if lo ≤ j ∧ j ≤ hi then zeroW s else s

theorem length_spend (lo hi : ℕ) (ss : List Stage) : (spend lo hi ss).length = ss.length := by
  simp [spend]

/-- The last stage of chain `k` (`trv.py` `PROGRAM`; `PassDriverTravelV2.Chain.last`). -/
def chainLast (k : ℕ) : ℕ :=
  match chainIdx k with
  | 0 => 1
  | 1 => 7
  | _ => 14

/-- The content with the working digits of chain `k` spent. -/
def spentContent (k : ℕ) (c : Content) : Content :=
  { c with cb := spend (sTarget k) (chainLast k) c.cb }

section Codec

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) (hn : code.tiles.length = n)

end Codec

end Tile.Construction.Chain.Word



end

-- source: Tile.Construction.Chain.TdnBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TdnBox

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero fullCells)

/-- **The leg-local frame of a `TDN.k` pass** over `b :: w` at base `u`: the
generator's `lift_pass` frame, in which the first-read (westmost) station's LU
is `(-1, 1, 1)` and the stations go east at pitch `32`.  It depends only on
the word length and the base (not on `j`, `p`, `b`). -/
def legLocal (w : List Bool) (u : Position 3) (q : Position 3) : Tile.Construction.Model.Scale.Pt :=
  (q 0 - u 0 + 32 * (w.length : ℤ), q 1 - u 1, q 2 - u 2)

/-- The `y`/`z` part of the R1 pass box, on a template cell. -/
def YZ (c : Cell) : Prop := -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18

instance (c : Cell) : Decidable (YZ c) := by unfold YZ; infer_instance

/-- The R1 pass box in the leg-local frame, for `L = w.length + 1` stations. -/
def InBox (w : List Bool) (c : Tile.Construction.Model.Scale.Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * ((w.length : ℤ) + 1) ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧
    -8 ≤ c.2.2 ∧ c.2.2 ≤ 18

end Tile.Construction.Chain.TdnBox



end


