-- Prove2me | solution 1 for Tile.Construction.Orientation.Origin.hin
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T20:03:09.722834+00:00
-- url     : https://prove2.me/submissions/5eb3ea02-3526-4798-bb3f-7e37e382e46b

import Definitions.hex_85.hex_26.Def_Tile_Construction_Orientation_Origin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Init.Core
import Init.Data.Char.Basic
import Init.Data.List.Basic
import Init.Data.Nat.Lemmas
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
import Init.Data.ToString.Basic
import Init.Prelude
import Init.SimpLemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Control.StateRef
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Int.Basic
import Init.Data.List.BasicAux
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Ord.UInt
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.Dynamic
import Init.GetElem
import Init.Meta.Defs
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.System.IO
import Init.System.ST
import Init.Util
import Init.WF
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.TreeMap.Basic
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.Sum.Basic
import Init.Data.Vector.Basic
import Init.Ext
import Init.PropLemmas
import Init.SizeOf
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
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
import Mathlib.Algebra.Star.Basic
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
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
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
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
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
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Nonempty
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
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Lex
import Mathlib.Order.Nat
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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Tauto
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
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
set_option linter.constructorNameAsVariable false

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

variable (s)

variable {s}

variable (s)

variable {s}

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Origin.LabelChars
section

set_option autoImplicit false

namespace Tile.Construction.Origin.LabelChars

open Lean Elab Command Meta

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

export Tile.Construction.Family.OriginELabelCert (charsTree tmap)

open Tile.Construction.Family.OriginELabelCert (child sub)

variable {α : Type}

theorem tall_get? (p : α → Bool) : ∀ (t : T α), tall p t = true → ∀ i v, t.get? i = some v →
    p v = true
  | .leaf, _, _, _, h => by cases h
  | .node n l v r, h, i, w, hw => by
      simp only [tall, Bool.and_eq_true] at h
      simp only [T.get?] at hw
      split_ifs at hw
      · exact tall_get? p l h.1.1 i w hw
      · cases hw; exact h.1.2
      · exact tall_get? p r h.2 _ w hw

theorem get?_isSome {t : T α} (hwf : t.wfB = true) {i : Nat} (hi : i < t.size) :
    ∃ v, t.get? i = some v := by
  rw [T.get?_eq _ hwf]
  rw [T.size_eq_length _ hwf] at hi
  exact ⟨_, List.getElem?_eq_getElem hi⟩

end Tile.Construction.Origin.LabelChars



end

-- source: Tile.Construction.Origin.Codebook
section

set_option autoImplicit false

namespace Tile.Construction.Origin.Codebook

open Lean Elab Meta

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.IndexTree Tile.Checker.TreeStock

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Origin.LabelChars

theorem E_cS : E cS = "c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" := by
  decide +kernel

end Tile.Construction.Origin.Codebook



end

-- source: Tile.Construction.Origin.Contact
section

set_option autoImplicit false

namespace Tile.Construction.Origin.Contact

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.IndexTree

open Tile.Checker.TreeStock (TileRow blankRow xm xp ym yp zm zp)

open Tile.Checker.TreeStock.Stock (dir_cases)

open Tile.Construction.Family.OriginEProbeData (nativeRowsTree)

open Tile.Construction.Origin.LabelChars (tall tall_get? get?_isSome)

open Tile.Construction.Origin.Codebook

theorem i_xm : idx xm = 0 := by decide

theorem i_xp : idx xp = 1 := by decide

theorem i_ym : idx ym = 2 := by decide

theorem i_yp : idx yp = 3 := by decide

theorem i_zm : idx zm = 4 := by decide

theorem i_zp : idx zp = 5 := by decide

theorem c_xm (r : TileRow) : r.code xm = r.xmCode := by simp [TileRow.code]

theorem c_xp (r : TileRow) : r.code xp = r.xpCode := by simp [TileRow.code, xm, xp]

theorem c_ym (r : TileRow) : r.code ym = r.ymCode := by simp [TileRow.code, xm, xp, ym]

theorem c_yp (r : TileRow) : r.code yp = r.ypCode := by simp [TileRow.code, xm, xp, ym, yp]

theorem c_zm (r : TileRow) : r.code zm = r.zmCode := by simp [TileRow.code, xm, xp, ym, yp, zm]

theorem c_zp (r : TileRow) : r.code zp = r.zpCode := by
  simp [TileRow.code, xm, xp, ym, yp, zm, zp]

/-- The input face receives. -/
theorem inp_in {r : TileRow} (h : rowOK r = true) : faceIn (idx (inp r)) (r.code (inp r)) =
    true := by
  have hs := h
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at hs
  have : ∃ q ∈ dirs, faceIn (idx q) (r.code q) = true := by
    by_contra hn
    push_neg at hn
    have := hs.2
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Bool.not_eq_true] at hn
    simp only [i_xm, i_xp, i_ym, i_yp, i_zm, i_zp, c_xm, c_xp, c_ym, c_yp, c_zm, c_zp] at hn
    simp [hn] at this
  obtain ⟨q, hq, hq'⟩ := this
  unfold inp
  cases hf : dirs.find? (fun q => faceIn (idx q) (r.code q)) with
  | none => exact absurd hq' (by simpa using List.find?_eq_none.mp hf q hq)
  | some q0 => simpa using List.find?_some hf

open Tile.Construction.Origin.Orient (rowAt)

/-- One cons cell adds one to the length; used to count a list literal cell by cell. -/
theorem length_cons_of_length {α : Type} {a : α} {l : List α} {n : Nat}
    (h : l.length = n) : (a :: l).length = n + 1 := by
  rw [List.length_cons, h]

/-- The RET/CD′ list has 195 rows: peel the literal one cell at a time, the remaining count
read off the numeral at each step. -/
theorem rcRows_length : rcRows.length = 195 := by
  unfold rcRows
  repeat' apply length_cons_of_length
  exact List.length_nil

/-- A probe/race row is a row of the tree. -/
theorem rowAt_native (hc : originCheck = true) (n : Nat) (hn : n < 17842) :
    nativeRowsTree.get? n = some (rowAt n) := by
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hwf, hsz⟩, -⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨r, hr⟩ := get?_isSome hwf (by rw [hsz]; exact hn)
  simp only [rowAt, hn, ↓reduceIte, hr, Option.getD_some]

/-- **Every ORIGIN row passes the local check.** -/
theorem row_ok (hc : originCheck = true) (n : Nat) (hn : n < rowCount) :
    rowOK (rowAt n) = true := by
  have hc' := hc
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨-, -⟩, hall⟩, hrc⟩, -⟩, -⟩ := hc'
  by_cases hn' : n < 17842
  · have h := tall_get? _ nativeRowsTree hall n (rowAt n) (rowAt_native hc n hn')
    simp only [Bool.and_eq_true] at h
    exact h.1
  · have hn18 : n < 18037 := hn
    have hk : n - 17842 < rcRows.length := by rw [rcRows_length]; omega
    have hrow : rowAt n = rcRows[n - 17842] := by
      simp only [rowAt, hn', ↓reduceIte]
      exact List.getD_eq_getElem _ _ hk
    rw [hrow]
    exact List.all_eq_true.mp hrc _ (List.getElem_mem hk)

end

end Tile.Construction.Origin.Contact



end

-- source: Tile.Construction.Origin.ContactRun
section

set_option autoImplicit false

namespace Tile.Construction.Origin.ContactRun

/-- **The one kernel run of the ORIGIN contact checker.** -/
theorem originCheck_true : Tile.Construction.Origin.Contact.originCheck = true := by decide +kernel

end Tile.Construction.Origin.ContactRun



end

-- source: Tile.Construction.Orientation.Origin
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Origin

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (TileRow blankRow xm xp ym yp zm zp)

open Tile.Checker.TreeStock.Stock (dir_cases)

open Tile.Construction.Family.OriginE (rotate tag frameLabel seal0 gateTile)

open Tile.Construction.Origin.Codebook (E dp rcRows rcDecode cS cG)

open Tile.Construction.Origin.Orient (rowAt)

open Tile.Construction.Origin.Contact (rowOK inp rowCount)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

attribute [local irreducible] Tile.Construction.Family.OriginERetCDData.nativeKeys

theorem rowTile_apply (j : Fin 4) (n : Nat) (e : Direction 3) :
    rowTile j n e = ((nt n ((σ j).symm e)).map tag).map (frameLabel j) := rfl

theorem originCheck : Tile.Construction.Origin.Contact.originCheck = true :=
  Tile.Construction.Origin.ContactRun.originCheck_true

theorem seal_spec : ∀ d : Direction 3, seal0 d =
    if d = ym then some sealIn else if d = zp then some (tag (E cS)) else none := by
  rw [Tile.Construction.Origin.Codebook.E_cS]
  apply dir_cases <;> decide +kernel

theorem tileRaw_row (j : Fin 4) (n : Nat) (hn : n < rowCount)
    (hmem : rowTile j n ∈ starInventory.stock) : tileRaw (.row j n hn hmem) = rowTile j n := rfl

theorem tileRaw_seal (j : Fin 4) (hmem : rotate j seal0 ∈ starInventory.stock) :
    tileRaw (.seal j hmem) = rotate j seal0 := rfl

theorem input_row (j : Fin 4) (n : Nat) (hn : n < rowCount)
    (hmem : rowTile j n ∈ starInventory.stock) :
    input (.row j n hn hmem) = σ j (inp (rowAt n)) := rfl

theorem input_seal (j : Fin 4) (hmem : rotate j seal0 ∈ starInventory.stock) :
    input (.seal j hmem) = σ j ym := rfl

theorem rotate_apply (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    rotate j t e = (t ((σ j).symm e)).map (frameLabel j) := rfl

theorem hin_proof : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .row j n hn hm => by
      rw [tileRaw_row j n hn hm, input_row j n hn hm, rowTile_apply, Equiv.symm_apply_apply]
      have hi := Tile.Construction.Origin.Contact.inp_in
          (Tile.Construction.Origin.Contact.row_ok originCheck n hn)
      unfold nt
      cases hc : (rowAt n).code (inp (rowAt n)) with
      | zero => rw [hc] at hi; cases hi
      | succ c => rfl
  | .seal j hm => by
      rw [tileRaw_seal j hm, input_seal j hm, rotate_apply, Equiv.symm_apply_apply, seal_spec]
      rfl

end

end Tile.Construction.Orientation.Origin



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Origin in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (TileRow blankRow xm xp ym yp zm zp) in
open Tile.Construction.Family.OriginE (rotate tag frameLabel seal0 gateTile) in
open Tile.Construction.Origin.Codebook (E dp rcRows rcDecode cS cG) in
open Tile.Construction.Origin.Orient (rowAt) in
open Tile.Construction.Origin.Contact (rowOK inp rowCount) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank) in
theorem solution :
    ∀ s : Src, (tileRaw s (input s)).isSome = true :=
  @Tile.Construction.Orientation.Origin.hin_proof
end
