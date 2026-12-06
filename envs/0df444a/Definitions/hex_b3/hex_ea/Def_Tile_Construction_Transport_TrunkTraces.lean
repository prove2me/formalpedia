-- Prove2me | Definitions.hex_b3.hex_ea.Def_Tile_Construction_Transport_TrunkTraces
-- name    : Tile_Construction_Transport_TrunkTraces
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-24T23:11:55.231487+00:00
-- url     : https://prove2.me/theorems/b3ea6228-9859-4bac-844e-f7d9e89e42d3
-- title:
--   Tile.Construction.Transport.TrunkTraces
-- statement:
--   The ALIGN/PACE column traces and exits of a dispatch root (transport proof §2.4, item 2).
--
--   Definition layer of module `Tile.Construction.Transport.TrunkTraces` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/TrunkTraces.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a7.hex_8d.Def_Tile_Construction_Align_PaceJ
import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp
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
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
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

set_option autoImplicit false

namespace Tile.Construction.Transport.TrunkTraces

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.PrefixEffect (SameMachine lift lift_cons lift_nil lift_append bitsF_eq_lift pick_false)

open Tile.Construction.Select.TraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin)

/-- The deterministic scan sees, before each bit, a machine state of key `≥ 4` with an
installed option on that bit. -/
def ScanRun (D : Data) : Nat → List Bool → Prop
  | _, [] => True
  | s, b :: bs => s < D.n ∧ 4 ≤ D.keyOf s ∧ D.opts s b ≠ [] ∧ ScanRun D (D.pick s b false).2 bs

theorem scanRun_append (D : Data) :
    ∀ (l₁ l₂ : List Bool) (s : Nat), ScanRun D s (l₁ ++ l₂) ↔
      ScanRun D s l₁ ∧ ScanRun D (D.tableScan s (lift l₁)).1 l₂
  | [], l₂, s => by simp [ScanRun, Data.tableScan]
  | b :: l₁, l₂, s => by
    simp only [List.cons_append, ScanRun, lift_cons, Data.tableScan, scanRun_append D l₁ l₂,
      and_assoc]

theorem pick_mem (D : Data) {s : Nat} {b : Bool} (h : D.opts s b ≠ []) :
    D.pick s b false ∈ D.opts s b := by
  rw [pick_false]
  cases ho : D.opts s b with
  | nil => exact absurd ho h
  | cons o l => simp

theorem row_mem_of (D : Data) {s : Nat} {b : Bool} (hn : s < D.n) (h : D.opts s b ≠ []) :
    (⟨s, b, (D.pick s b false).1, (D.pick s b false).2⟩ : Row) ∈ D.rows :=
  (D.mem_rows _).mpr ⟨hn, pick_mem D h⟩

/-- **A scan run is an installed option path**, writing the scan's bits. -/
theorem path_of_scanRun (D : Data) :
    ∀ (input : List Bool) (s : Nat), ScanRun D s input →
      OutputPath D s input (D.tableScan s (lift input)).2 (D.tableScan s (lift input)).1
  | [], s, _ => .nil s
  | b :: bs, s, ⟨hn, hk, hne, hrest⟩ => by
    have tail := path_of_scanRun D bs _ hrest
    simp only [lift_cons, Data.tableScan]
    exact .cons s b bs _ _ ⟨s, b, (D.pick s b false).1, (D.pick s b false).2⟩
      (row_mem_of D hn hne) rfl rfl hk tail

/-- `ScanRun` through the balanced record view. -/
def scanRunT (t : Tile.Checker.IndexTree.T Rec) (n : Nat) : Nat → List Bool → Bool
  | _, [] => true
  | s, b :: bs => decide (s < n) && decide (4 ≤ keyT t s) && !(optsT t s b).isEmpty &&
      scanRunT t n ((optsT t s b).getD 0 (false, 0)).2 bs

section Generic

variable {σ : Type} [DecidableEq σ]

/-- From every code, every admissible symbol of the alphabet is a scan run. -/
def codeScanB (adm : σ → Sym → Bool) (alpha : List Sym) (t : Tile.Checker.IndexTree.T Rec)
    (n : Nat) (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => alpha.all fun s => !adm x.1 s || scanRunT t n x.2 (encF s)

/-- From every final code, the end symbol `E` is a scan run. -/
def codeEndB (fin : σ → Bool) (t : Tile.Checker.IndexTree.T Rec) (n : Nat)
    (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => !fin x.1 || scanRunT t n x.2 (encF Sym.E)

/-- The final-phase test of a product state. -/
def finG (g : Ph × σ) : Bool := decide (g.1 = phFin)

end Generic

/-- **The ALIGN/PACE scan check** of a certified BF table (`t` its record tree): both phase
headers, every admissible symbol from every code, `E` from every final code. -/
def phaseCheck (t : Tile.Checker.IndexTree.T Rec) (T : BFTable) : Bool :=
  scanRunT t T.data.n T.alignStart [true] && scanRunT t T.data.n T.paceStart [true] &&
    codeScanB (admG alignAdm) alignAlphabet t T.data.n (alignCodeOf T.alignCode) &&
    codeEndB finG t T.data.n (alignCodeOf T.alignCode) &&
    codeScanB (admG paceAdm) paceAlphabet t T.data.n (paceCodeOf T.paceCode) &&
    codeEndB finG t T.data.n (paceCodeOf T.paceCode)

open Tile.Construction.Align.Chain (sideTable phaseT)

theorem sideTable_machine (side : Fin 4) (odd : Bool) :
    SameMachine (cbpData side odd) (sideTable side odd).data := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

theorem sideTable_keys (side : Fin 4) (odd : Bool) :
    (sideTable side odd).keyALIGN = 0 ∧ (sideTable side odd).keyPACE = 2 ∧
      (sideTable side odd).keyFUP = 1 := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

section Columns

variable {side : Fin 4} {odd : Bool} {D : Data}

theorem scanRun_take {start : Nat} {word : List Bool} (h : ScanRun D start word) (c : Nat) :
    ScanRun D start (word.take c) := by
  rw [← List.take_append_drop c word, scanRun_append] at h
  exact h.1

theorem scanRun_drop {start : Nat} {word : List Bool} (h : ScanRun D start word) (c : Nat) :
    ScanRun D (D.tableScan start (lift (word.take c))).1 (word.drop c) := by
  rw [← List.take_append_drop c word, scanRun_append] at h
  exact h.2

theorem scanRun_at {start : Nat} {word : List Bool} (h : ScanRun D start word)
    (c : Fin word.length) :
    (D.tableScan start (lift (word.take c.val))).1 < D.n ∧
      D.opts (D.tableScan start (lift (word.take c.val))).1 (word[c.val]'c.isLt) ≠ [] := by
  have h2 := scanRun_drop h c.val
  rw [List.drop_eq_getElem_cons c.isLt] at h2
  exact ⟨h2.1, h2.2.2.1⟩

/-- The column trace of a scan run at column `c`: the scan's state and written prefix before
`c`, and the scan's row reading `word[c]`. -/
def scanColumn (hM : SameMachine (cbpData side odd) D) (start : Nat) (word : List Bool)
    (h : ScanRun D start word) (c : Fin word.length) : CbpColumn side odd start word c where
  writtenPrefix := (D.tableScan start (lift (word.take c.val))).2
  state := (D.tableScan start (lift (word.take c.val))).1
  path := hM.symm.outputPath (path_of_scanRun D _ start (scanRun_take h c.val))
  row := ⟨(D.tableScan start (lift (word.take c.val))).1, word[c.val]'c.isLt,
    (D.pick (D.tableScan start (lift (word.take c.val))).1 (word[c.val]'c.isLt) false).1,
    (D.pick (D.tableScan start (lift (word.take c.val))).1 (word[c.val]'c.isLt) false).2⟩
  row_mem := hM.rows_eq ▸ row_mem_of D (scanRun_at h c).1 (scanRun_at h c).2
  source_eq := rfl
  read_eq := rfl

theorem scan_take_succ (start : Nat) (word : List Bool) (c : Fin word.length) :
    D.tableScan start (lift (word.take (c.val + 1))) =
      ((D.pick (D.tableScan start (lift (word.take c.val))).1 (word[c.val]'c.isLt) false).2,
        (D.tableScan start (lift (word.take c.val))).2 ++
          [(D.pick (D.tableScan start (lift (word.take c.val))).1 (word[c.val]'c.isLt)
              false).1]) := by
  rw [List.take_succ_eq_append_getElem c.isLt, lift_append, D.tableScan_append]
  simp [lift, Data.tableScan]

theorem scanColumn_last (hM : SameMachine (cbpData side odd) D) (start : Nat) (word : List Bool)
    (h : ScanRun D start word) (c : Fin word.length) (hc : c.val + 1 = word.length) :
    (scanColumn hM start word h c).row.t = (D.tableScan start (lift word)).1 ∧
      (scanColumn hM start word h c).writtenPrefix ++ [(scanColumn hM start word h c).row.bp] =
        (D.tableScan start (lift word)).2 := by
  have hs := scan_take_succ (D := D) start word c
  rw [hc, List.take_length] at hs
  simp only [scanColumn]
  rw [hs]
  exact ⟨rfl, rfl⟩

/-- The exit of a scan run with a live final key. -/
def scanExit (hM : SameMachine (cbpData side odd) D) (start : Nat)
    (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (h : ScanRun D start word.bits)
    (hlen : 0 < word.bits.length) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (hkey : D.keyOf (D.tableScan start (lift word.bits)).1 = keyId key) :
    CbpExit word side odd start where
  column := ⟨word.bits.length - 1, by omega⟩
  final := by simp only; omega
  trace := scanColumn hM start word.bits h ⟨word.bits.length - 1, by omega⟩
  key := key
  live := by
    rw [hM.keyOf_eq, (scanColumn_last hM start word.bits h ⟨word.bits.length - 1, by omega⟩
      (by simp only; omega)).1]
    exact hkey

end Columns

section Root

variable (root : Root)

theorem phaseWord_pos (phase : Nat) : 0 < (root.phaseWord phase).bits.length := by
  show 0 < (true :: _).length
  simp

theorem lift_phaseWord (phase : Nat) :
    lift (root.phaseWord phase).bits =
      (true, false) :: Tile.Construction.Align.PaceJ.BFTableJ.phaseWord root.content root.live
          root.chosen.val phase := by
  show lift (true :: Tile.Construction.Select.SiteIndex.bits _) = _
  rw [lift_cons, Tile.Construction.Align.PaceJ.BFTableJ.phaseWord, bitsF_eq_lift]
  rfl

/-- The table facts of phase `phase` (`Tile.Construction.Align.PaceJ.BFTableJ.phase_table`). -/
theorem phase_facts (phase : Fin (root.content.n + 1)) :
    ((sideTable root.side (root.phaseParity phase.val)).data.tableScan (root.phaseStart phase.val)
        (lift (root.phaseWord phase.val).bits)).2 = root.rawPhaseWord (phase.val + 1) ∧
      (sideTable root.side (root.phaseParity phase.val)).data.keyOf
        ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
            (root.phaseStart phase.val)
          (lift (root.phaseWord phase.val).bits)).1 = keyId (root.phaseKey phase.val) := by
  set T := sideTable root.side (root.phaseParity phase.val)
  have hf := Tile.Construction.Align.PaceJ.BFTableJ.phase_table T root.content root.framed
      root.wellFormed
    root.live.1 root.firstLive root.lastLive root.live.2 root.chosen.val root.chosen.isLt phase.val
    (by omega)
  rw [lift_phaseWord, Data.tableScan_fst]
  refine ⟨hf.1, ?_⟩
  have h2 : T.data.keyOf (Data.tableRun T.data (root.phaseStart phase.val) ((true, false) ::
      Tile.Construction.Align.PaceJ.BFTableJ.phaseWord root.content root.live root.chosen.val
          phase.val)) =
      Tile.Construction.Align.PaceJ.BFTableJ.phaseKid T root.chosen.val root.content.n phase.val :=
          hf.2
  rw [h2]
  obtain ⟨ha, hp, hu⟩ : T.keyALIGN = 0 ∧ T.keyPACE = 2 ∧ T.keyFUP = 1 :=
    sideTable_keys root.side (root.phaseParity phase.val)
  unfold Tile.Construction.Align.PaceJ.BFTableJ.phaseKid Root.phaseKey
  split_ifs <;> simp only [keyId, ha, hp, hu]

end Root

end Tile.Construction.Transport.TrunkTraces


