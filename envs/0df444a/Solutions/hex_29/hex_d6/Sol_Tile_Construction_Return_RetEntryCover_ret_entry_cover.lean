-- Prove2me | solution 1 for Tile.Construction.Return.RetEntryCover.ret_entry_cover
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:01:47.70261+00:00
-- url     : https://prove2.me/submissions/dde63b79-0e18-4b22-a339-372ab4b7c7d7

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
import Definitions.hex_44.hex_d8.Def_Tile_Construction_Probe_TailSim
import Theorems.hex_ce.hex_a2.Thm_Tile_Construction_Probe_EntryCover_q6_role_of_delivered
import Theorems.hex_02.hex_73.Thm_Tile_Construction_Prefix_PrefixReader_stationSides_parts
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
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
import Aesop.Search.Queue
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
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
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Init.Data.Bool
import Init.Data.List.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Finset.SDiff
import Batteries.Data.Fin.Lemmas
import Init.Data.Nat.Lemmas
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Ext
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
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
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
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
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Option.Lemmas
import Init.Data.Nat.ToString
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.ReaderWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.Q6serGen

theorem qrun_append (s : QState) (u v : List Bool) :
    qrun s (u ++ v) = ((qrun s u).1 ++ (qrun (qrun s u).2 v).1, (qrun (qrun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append, qrun, ih, List.cons_append]

/-- In counter `i`, one digit pair `(β, α)` is written `(β, β)`. -/
theorem pair_table : ∀ i, i < 16 → 1 ≤ i → ∀ β α : Bool,
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) := by
  decide +kernel

theorem pair_step (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) (β α : Bool) :
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) :=
  pair_table i (by omega) hi β α

/-- A separator after counter `i < 15` is copied unmarked and opens counter `i + 1`. -/
theorem sep_table : ∀ i, i < 15 → 1 ≤ i → ∀ m : Bool,
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) := by
  decide +kernel

theorem sep_step (i : Nat) (hi : 1 ≤ i) (hi' : i < 15) (m : Bool) :
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) :=
  sep_table i hi' hi m

/-- The first separator (read in the `MARK` state) is copied unmarked. -/
theorem mark_step : ∀ m : Bool, qrun qMark (sepSym m) = (sepSym false, qB 1) := by
  decide +kernel

/-- The unmarked separator after counter `15` closes the block. -/
theorem last_step : qrun (qB 15) (sepSym false) = (sepSym false, qBody) := by
  decide +kernel

/-- **One counter is restored**: from the state of counter `i`, any list of
digit pairs is written with every working digit equal to its pristine digit,
and the driver stays in counter `i`. -/
theorem counter_restore (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) :
    ∀ c : List (Bool × Bool), qrun (qB i) (pairsIn c) = (pairsOut c, qB i) := by
  intro c
  induction c with
  | nil => rfl
  | cons p c ih =>
      have hin : pairsIn (p :: c) = (bitSym p.1 ++ bitSym p.2) ++ pairsIn c := by
        simp [pairsIn]
      have hout : pairsOut (p :: c) = (bitSym p.1 ++ bitSym p.1) ++ pairsOut c := by
        simp [pairsOut]
      rw [hin, hout, qrun_append, pair_step i hi hi' p.1 p.2]
      simp only [ih]

/-- Counters `i+1 .. i+k` (each a marked or unmarked separator and a counter),
read from the state of counter `i`, are written restored and unmarked. -/
theorem fields_restore :
    ∀ (fs : List (Bool × List (Bool × Bool))) (i : Nat), 1 ≤ i → i + fs.length ≤ 15 →
      qrun (qB i) (fieldsIn fs) = (fieldsOut fs, qB (i + fs.length)) := by
  intro fs
  induction fs with
  | nil => intro i _ _; rfl
  | cons f fs ih =>
      intro i hi hlen
      simp only [List.length_cons] at hlen
      have hin : fieldsIn (f :: fs) = sepSym f.1 ++ (pairsIn f.2 ++ fieldsIn fs) := by
        simp [fieldsIn]
      have hout : fieldsOut (f :: fs) = sepSym false ++ (pairsOut f.2 ++ fieldsOut fs) := by
        simp [fieldsOut]
      rw [hin, hout, qrun_append, sep_step i hi (by omega) f.1]
      simp only
      rw [qrun_append, counter_restore (i + 1) (by omega) (by omega) f.2]
      simp only
      rw [ih (i + 1) (by omega) (by omega)]
      simp only [List.length_cons]
      refine Prod.ext rfl ?_
      simp only
      congr 1
      omega

/-- **The counter block is restored (`a := b`, marks cleared).**  For every
first counter `c₁` with separator mark `m`, and every fourteen further counters
`fs` (each with its own separator mark), the Q6SER driver entering the block in
the `MARK` state writes the block with every separator unmarked and every
working digit equal to its pristine digit, and leaves it in the `BODY` state.
Widths and digits are arbitrary. -/
theorem counterBlock_restore (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    qrun qMark (sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false) =
      (sepSym false ++ pairsOut c ++ fieldsOut fs ++ sepSym false, qBody) := by
  rw [qrun_append, qrun_append, qrun_append, mark_step m]
  simp only
  rw [counter_restore 1 le_rfl (by omega) c]
  simp only
  rw [fields_restore fs 1 le_rfl (by omega), hfs]
  simp only
  rw [last_step]

end Tile.Construction.Prefix.ReaderWord



end

-- source: Tile.Construction.Prefix.ReaderTriggerWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord

/-- State-only form of `qrun_append`, used to compose symbol and block facts
without imposing any claim about the driver's rewritten output. -/
theorem qrun_append_state (s : QState) (u v : List Bool) :
    (qrun s (u ++ v)).2 = (qrun (qrun s u).2 v).2 := by
  simp only [qrun_append]

/-- The header reaches MARK for either choice of each direction bit. -/
theorem header_state : ∀ d0 d1 : Bool, (qrun qInitial (header d0 d1)).2 = qMark := by
  decide +kernel

/-- Every allowed BODY symbol returns to BODY.  The cases are finite checks
against the emitted Q6SER transition table. -/
theorem bodySymbol_state (s : BodySymbol) :
    (qrun qBody (bodySymbolBits s)).2 = qBody := by
  cases s with
  | boundary mark dagger => cases mark <;> cases dagger <;> decide +kernel
  | segment bit => cases bit <;> decide +kernel
  | direction bit => cases bit <;> decide +kernel
  | flag a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- Arbitrary finite BODY lists preserve BODY, by concatenating the
single-symbol state facts. -/
theorem bodyBits_state (body : List BodySymbol) :
    (qrun qBody (bodyBits body)).2 = qBody := by
  induction body with
  | nil => rfl
  | cons s body ih =>
      change (qrun qBody (bodySymbolBits s ++ bodyBits body)).2 = qBody
      rw [qrun_append_state, bodySymbol_state, ih]

/-- The fifteen-counter block reaches BODY, inheriting arbitrary widths,
marks and digit values from the existing restoration theorem. -/
theorem counterBlock_state (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    (qrun qMark (counterBlock m c fs)).2 = qBody := by
  exact congrArg Prod.snd (counterBlock_restore m c fs hfs)

/-- Every delivered prefix reaches BODY immediately before its tail-opening
separator.  Exactly fifteen counters are required; their widths and contents,
the two direction bits and all BODY symbols are arbitrary. -/
theorem prefix_state (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) :
    (qrun qInitial (wordPrefix d0 d1 m c fs body)).2 = qBody := by
  unfold wordPrefix
  rw [qrun_append_state, qrun_append_state, header_state,
    counterBlock_state m c fs hfs, bodyBits_state]

/-- Split the delivered input immediately before its tail-opening separator.
This associates the row producer's leading-bit format with the prefix theorem. -/
theorem deliveredWord_split (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol)
    (ds : List Bool) :
    deliveredWord d0 d1 m c fs body ds =
      wordPrefix d0 d1 m c fs body ++ sepSym false ++ probeTail ds := by
  simp [deliveredWord, deliveredTail, wordPrefix, header, List.append_assoc]

/-- The explicit trigger suffix has three remaining separator bits, six bits
per probe digit, and twelve final separator/end bits. -/
theorem triggerSuffix_length (ds : List Bool) :
    (triggerSuffix ds).length = 15 + 6 * ds.length := by
  simp only [triggerSuffix, probeTail, List.length_append, probeBits_length,
    sepSym, endSym, List.length_cons, List.length_nil]
  omega

end Tile.Construction.Prefix.ReaderTriggerWord



end

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

/-- Every generation keeps the initial probe word's station count. -/
@[simp] theorem probeRow_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 19 + 6 * ds.length := by
  simp only [probeWord_length, rowWord_length]

end Tile.Construction.Probe.Word



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

namespace Move

@[simp] theorem toPlacement_position (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) :
    (toPlacement S move).position = move.1 := rfl

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

open Tile.Geometry.Segments (polyline)

theorem mem_famA (m : ℕ) (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famA m T k ↔ ∃ i : ℕ, i < k ∧ ∃ t ∈ T, c = addCell (aAnchor m i) t
  | 0 => by simp [famA]
  | k + 1 => by
      rw [famA, List.mem_append, mem_famA m T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem mem_famB (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famB T k ↔ ∃ g : ℕ, g < k ∧ ∃ t ∈ T, c = addCell (bAnchor g) t
  | 0 => by simp [famB]
  | k + 1 => by
      rw [famB, List.mem_append, mem_famB T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Prefix.ProbeTailCellSim
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailCellSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

variable {d : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]

namespace DriverCellSim

variable {N : Driver d A} {S : Driver d B} (C : DriverCellSim N S)

include C

/-- Station origins agree (equal pitch). -/
theorem origin_eq (k : ℕ) : S.origin k = N.origin k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Driver.origin_succ, Driver.origin_succ, ih, C.shift]

/-- The cells of a placed station agree. -/
theorem placed_pos (q : N.State) (b : Bool) (k : ℕ) :
    (S.placed (C.state q) b k).map Prod.fst = (N.placed q b k).map Prod.fst := by
  have h := C.template_pos q b
  simp only [Driver.placed, List.map_map, Function.comp_def, translateMove] at h ⊢
  rw [C.origin_eq k]
  have h' := congrArg (List.map (Position.translate (N.origin k))) h
  simpa only [List.map_map, Function.comp_def] using h'

/-- **The pass schedules have the same positions**, station by station. -/
theorem passSchedule_positions (SS : System d B) (SN : System d A) (q : N.State)
    (w : List Bool) :
    (S.passSchedule SS (C.state q) w).map (·.position) =
      (N.passSchedule SN q w).map (·.position) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
      rw [Driver.passSchedule_cons, Driver.passSchedule_cons, List.map_append,
        List.map_append, ← C.step q b, ih (N.step q b)]
      congr 1
      have h := C.placed_pos q b w.length
      simpa only [Driver.stationSchedule, List.map_map, Function.comp_def,
        Move.toPlacement_position] using h

end DriverCellSim

end Tile.Construction.Prefix.ProbeTailCellSim



end

-- source: Tile.Construction.Passes.Lift.StationGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Station

/-- A station's cells are the reader prefix of its read bit followed by its suffix. -/
theorem positions_eq (b w tail trigger : Bool) :
    positions b w tail trigger = Tile.Checker.ReaderStock.readerPrefix b ++
        suffix b w tail trigger := by
  cases b <;>
  first
  | (simp only [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]; done)
  | rfl
  | (simp [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY]; done)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Passes.Lift.SemanticGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry

/-- The single trigger geometry inserts the source BACKWRITE polyline. -/
theorem trigger_geometry :
    positions false false false true = Tile.Construction.Prefix.Q6serGen.qgeom 4 := by
  first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Prefix.StationGeometryCells
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationGeometryCells

open Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.PrefixStructuralReader (Role readerPos)

open Tile.Construction.Passes.Lift.SemanticGeometry (positions store returning double marker backwrite guide)

/-- The BACKWRITE link is its source path, read in order. -/
theorem backwrite_eq_map :
    backwrite = Tile.Construction.Prefix.Backwrite.backwritePoints.map fun q =>
        pos q.1 q.2.1 q.2.2 := by
  apply List.ext_getElem
  · simp [backwrite, Tile.Construction.Prefix.Backwrite.backwrite_length]
  · intro i h1 h2
    simp [backwrite, Tile.Construction.Prefix.Backwrite.backwritePoint]

/-- A cell of the BACKWRITE source path is a cell of the trigger station path. -/
theorem backwrite_index_mem (b w tail : Bool) (k : Nat) {x y z : ℤ}
    (h : Tile.Construction.Prefix.Backwrite.backwritePoints[k]? = some (x, y, z)) :
    pos x y z ∈ positions b w tail true := by
  have hp : ((x, y, z) : ℤ × ℤ × ℤ) ∈ Tile.Construction.Prefix.Backwrite.backwritePoints :=
    List.mem_iff_getElem?.mpr ⟨k, h⟩
  have hm : pos x y z ∈ backwrite := by
    rw [backwrite_eq_map]
    exact List.mem_map.mpr ⟨_, hp, Eq.refl _⟩
  simp only [positions, ↓reduceIte, List.mem_append, hm, or_true, true_or]

end Tile.Construction.Prefix.StationGeometryCells



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

theorem resetLowerFirst_points (p : Parity) :
    (resetLowerFirst p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) := by
  cases p <;> rfl

theorem resetLowerMid_points (p : Parity) :
    (resetLowerMid p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) := by
  cases p <;> rfl

theorem resetWest_points (p : Parity) :
    (resetWest p).map resetEntryPt = (Tile.Construction.Prefix.Stitch.points .west).map
        (resetShift 31) := by
  cases p <;> rfl

theorem resetMfork_points (p : Parity) : (resetMfork p).map resetEntryPt = [(-1, 8, 5)] := by
  cases p <;> rfl

theorem resetHead_points (p : Parity) :
    (resetHead p).map resetEntryPt =
      (Tile.Construction.Prefix.ProbeResetLN.points .head).map (resetShift (-1)) := by
  cases p <;> rfl

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Probe.GuideProducer
section

set_option autoImplicit false

namespace Tile.Construction.Probe.GuideProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **Common template cells are placed at every station.**  If the cell `c`
occurs in every station template of the driver `D`, then for every row `w`
read from any state and every station index `k < w.length` (the station with
`k` symbols still to read), the pass schedule contains a placement at
`c` translated to the origin of that station. -/
theorem passSchedule_hits (D : Driver d Label) (S : System d Label) (c : Position d)
    (hc : ∀ s b, c ∈ (D.template s b).map Prod.fst) :
    ∀ (w : List Bool) (s : D.State) (k : ℕ), k < w.length →
      ∃ pl ∈ D.passSchedule S s w, pl.position = Position.translate (D.origin k) c := by
  intro w
  induction w with
  | nil => intro s k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons b w ih =>
      intro s k hk
      rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons]
      rcases Nat.lt_or_ge k w.length with hlt | hge
      · obtain ⟨pl, hmem, hpos⟩ := ih (D.step s b) k hlt
        exact ⟨pl, List.mem_append_right _ hmem, hpos⟩
      · have hkw : k = w.length := by
          simp only [List.length_cons] at hk
          omega
        subst hkw
        obtain ⟨m, hm, hmc⟩ := List.mem_map.mp (hc s b)
        refine ⟨Move.toPlacement S (translateMove (D.origin w.length) m),
          List.mem_append_left _ ?_, ?_⟩
        · unfold Tile.Construction.Passes.Driver.Driver.stationSchedule
            Tile.Construction.Passes.Driver.Driver.placed
          rw [List.map_map]
          exact List.mem_map.mpr ⟨m, hm, rfl⟩
        · simp [translateMove, hmc]

end Hits

/-- The eight PROBE6 coordinate templates are the source geometries of the eight
parity/read/write triples (`Tile.Construction.Passes.Lift.ProbeGeometry.shape`). -/
theorem shape_cover : ∀ n, n < 8 → ∃ p b w : Bool,
    Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w = n := by
  decide

/-- Every source station geometry passes through the guide cell: it is the forty-first cell of
the guide polyline, the turning point `(31, 8, 6)`. -/
theorem guide_mem_positions (p b w : Bool) : guideCell ∈
    Tile.Construction.Passes.Lift.ProbeGeometry.positions p b w := by
  have h40 : Tile.Construction.Prefix.ProbeGuide.thisPoint (40 : Fin 63) = (31, 8, 6) := by decide
  have hg : guideCell ∈ Tile.Construction.Passes.Lift.ProbeGeometry.guide :=
    List.mem_map.mpr ⟨40, List.mem_finRange _, by simp only [h40, guideCell]⟩
  unfold Tile.Construction.Passes.Lift.ProbeGeometry.positions
  exact List.mem_append_left _ (List.mem_append_right _ hg)

theorem pgeom_guide : ∀ n, n < 8 → guideCell ∈ pgeom n := by
  intro n hn
  obtain ⟨p, b, w, hs⟩ := shape_cover n hn
  rw [← hs, ← Tile.Construction.Passes.Lift.ProbeGeometry.source_geometry]
  exact guide_mem_positions p b w

theorem pgeoOf_lt (p : Parity) (s : PState) (b : Bool) : pgeoOf p s b < 8 := by
  cases p <;> cases s <;> cases b <;> decide

/-- **Every PROBE6 station template contains the guide cell.** -/
theorem probe_guide_mem (p : Parity) (s : PState) (b : Bool) :
    guideCell ∈ (localMoves p s b).map Prod.fst := by
  have hlen := plen_ok p s b
  have hgeom : (localMoves p s b).map Prod.fst = pgeom (pgeoOf p s b) := by
    rw [localMoves_fst]
    unfold ptemplate
    rw [List.map_fst_zip (le_of_eq hlen)]
  rw [hgeom]
  exact pgeom_guide _ (pgeoOf_lt p s b)

end Tile.Construction.Probe.GuideProducer



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem dec_atE (v : Cell) (e : Entry) :
    dec (atE v e) = translateMove (cellPos v) (dec e) := by
  show (cellPos (addCell v e.cell), _) = (Position.translate (cellPos v) (cellPos e.cell), _)
  rw [cellPos_addCell]
  rfl

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Prefix.ReaderBackwriteProducer
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderBackwriteProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader

open Tile.Construction.Prefix.ReaderWord (qrun)

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **Template cells are placed at their station.**  For a station `t` of the
row `w` read from `s` (entered state, symbol, remaining suffix), every cell of
its template is placed, in the pass schedule of the row, translated to the
origin of the station with `t.2.2.length` symbols still to read. -/
theorem passSchedule_station_hits (D : Driver d Label) (S : System d Label) :
    ∀ (w : List Bool) (s : D.State) (t : D.State × Bool × List Bool),
      t ∈ D.stations s w → ∀ c ∈ (D.template t.1 t.2.1).map Prod.fst,
        ∃ pl ∈ D.passSchedule S s w,
          pl.position = Position.translate (D.origin t.2.2.length) c := by
  intro w
  induction w with
  | nil => intro s t ht; simp at ht
  | cons b w ih =>
      intro s t ht c hc
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons]
      rcases ht with rfl | ht
      · obtain ⟨m, hm, hmc⟩ := List.mem_map.mp hc
        refine ⟨Move.toPlacement S (translateMove (D.origin w.length) m),
          List.mem_append_left _ ?_, ?_⟩
        · unfold Tile.Construction.Passes.Driver.Driver.stationSchedule
            Tile.Construction.Passes.Driver.Driver.placed
          rw [List.map_map]
          exact List.mem_map.mpr ⟨m, hm, rfl⟩
        · simp [translateMove, hmc]
      · obtain ⟨pl, hmem, hpos⟩ := ih (D.step s b) t ht c hc
        exact ⟨pl, List.mem_append_right _ hmem, hpos⟩

end Hits

/-- **The trigger template contains the backwrite cell.** The trigger reads geometry `4`, the
trigger station path, and `(-96, 20, -15)` is cell `366` of its BACKWRITE link. -/
theorem backwrite_mem :
    backwriteCell ∈ (localMoves .q_BODY_15_0_p00 false).map Prod.fst := by
  have hlen := (stationSides_parts .q_BODY_15_0_p00 false).2.2.2.2.2.1
  rw [localMoves_fst]
  unfold qtemplate
  rw [List.map_fst_zip (le_of_eq hlen)]
  have hg : qgeoOf .q_BODY_15_0_p00 false = 4 := Eq.refl 4
  rw [hg, ← Tile.Construction.Passes.Lift.SemanticGeometry.trigger_geometry]
  have h366 : Tile.Construction.Prefix.Backwrite.backwritePoints[366]? = some (-96, 20, -15) := by
      decide
  unfold backwriteCell
  exact Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h366

end Tile.Construction.Prefix.ReaderBackwriteProducer



end

-- source: Tile.Construction.Probe.ResetBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetBoxes

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox)

theorem entry_cell_map (L : List Entry) : L.map Entry.cell = L.map resetEntryPt := rfl

end Tile.Construction.Probe.ResetBoxes



end

-- source: Tile.Construction.Prefix.ReaderTriggerRead
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderTriggerRead

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord Tile.Construction.Prefix.ReaderBackwriteProducer

/-- A station reached after reading a prefix is also a station of the complete
word, with exactly the same remaining suffix. Induction advances the entry state
through the prefix using the actual Q6SER transition table. -/
theorem station_after_prefix (pre rest : List Bool) (s : QState)
    (t : QState × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations (qrun s pre).2 rest) :
    t ∈ q6serDriver.stations s (pre ++ rest) := by
  induction pre generalizing s with
  | nil => exact ht
  | cons b pre ih =>
      exact List.mem_cons_of_mem _ (ih (qdelta s b).2 ht)

/-- The third bit of an unmarked separator read in BODY is the trigger bit.
The suffix is the separator's remaining `100`, followed by the untouched tail. -/
theorem tail_separator_trigger (rest : List Bool) :
    ((.q_BODY_15_0_p00 : QState), false, [true, false, false] ++ rest) ∈
      q6serDriver.stations qBody (sepSym false ++ rest) := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Every delivered word in the ABI reads the BACKWRITE trigger, with the
explicit suffix `triggerSuffix ds`. The only shape constraint is that the first
counter is followed by fourteen further counters; widths and digits are free. -/
theorem delivered_trigger_read (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) (ds : List Bool) :
    ((.q_BODY_15_0_p00 : QState), false, triggerSuffix ds) ∈
      q6serDriver.stations qInitial (deliveredWord d0 d1 m c fs body ds) := by
  rw [deliveredWord_split, List.append_assoc]
  apply station_after_prefix
  rw [prefix_state d0 d1 m c fs hfs body]
  exact tail_separator_trigger (probeTail ds)

end Tile.Construction.Prefix.ReaderTriggerRead



end

-- source: Tile.Construction.Probe.ResetData
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

open Tile.Construction.Probe.ResetBoxes

open Tile.Checker.SegmentBoxes (Cover segBox)

/-- The cells of a piece, rewritten through the source path it translates. -/
theorem cells_of_points {L : List Entry} {P : List Cell} {d : ℤ}
    (hL : L.map resetEntryPt = P.map (resetShift d)) : L.map Entry.cell = P.map (resetShift d) := by
  rw [entry_cell_map, hL]

theorem colT_cells (p : Parity) (s : Bool) : (colT p s).map Entry.cell = colCells s := by
  cases s
  · change (resetLowerMid p ++ resetWest p ++ resetMfork p).map Entry.cell =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) ++
        (Tile.Construction.Prefix.Stitch.points .west).map (resetShift 31) ++ [(-1, 8, 5)]
    rw [List.map_append, List.map_append, cells_of_points (resetLowerMid_points p),
      cells_of_points (resetWest_points p), entry_cell_map (resetMfork p), resetMfork_points p]
  · change (resetLowerFirst p ++ resetWest p ++ resetMfork p).map Entry.cell =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) ++
        (Tile.Construction.Prefix.Stitch.points .west).map (resetShift 31) ++ [(-1, 8, 5)]
    rw [List.map_append, List.map_append, cells_of_points (resetLowerFirst_points p),
      cells_of_points (resetWest_points p), entry_cell_map (resetMfork p), resetMfork_points p]

theorem head_cells (p : Parity) :
    (resetHead p).map Entry.cell = (Tile.Construction.Prefix.ProbeResetLN.points .head).map
        (resetShift (-1)) :=
  cells_of_points (resetHead_points p)

/-- The cells the reset writes for the next row and the RET reader: the cap
`(31, 18, 1)` of the first lower path, the reset cell `(31, 19, 0)` of the
middle lower paths, the head marks `(-1, 25, 4)` and `(-1, 21, -1)`. -/
theorem writes_mem (p : Parity) :
    ((31, 18, 1) : Cell) ∈ (colT p true).map Entry.cell ∧
      ((31, 19, 0) : Cell) ∈ (colT p false).map Entry.cell ∧
      ((-1, 25, 4) : Cell) ∈ (resetHead p).map Entry.cell ∧
      ((-1, 21, -1) : Cell) ∈ (resetHead p).map Entry.cell := by
  have h : ((31, 18, 1) : Cell) ∈ colCells true ∧ ((31, 19, 0) : Cell) ∈ colCells false ∧
      ((-1, 25, 4) : Cell) ∈ (Tile.Construction.Prefix.ProbeResetLN.points .head).map
          (resetShift (-1)) ∧
      ((-1, 21, -1) : Cell) ∈ (Tile.Construction.Prefix.ProbeResetLN.points .head).map
          (resetShift (-1)) := by
    decide +kernel
  rw [colT_cells, colT_cells, head_cells]
  exact h

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Return.RetCutProducerJoin
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetCutProducerJoin

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Prefix.Q6serGen (Parity)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

/-- The Q6SER backwrite at local `(-96, 20, -15)` supplies RET's `cbCell`
provided the trigger station lands at RET offset `(96, -17, 14)`. This
explicit cross-stage premise must come from the actual trigger placement. -/
theorem q6_backwrite_eq_ret_cb
    (vRet vQ : Position 3) (r : List Bool)
    (horigin : Position.translate vQ (Tile.Construction.Prefix.PrefixReader.q6serDriver.origin
        r.length) =
      Position.translate vRet (pos 96 (-17) 14)) :
    Position.translate vQ
        (Position.translate (Tile.Construction.Prefix.PrefixReader.q6serDriver.origin r.length)
          Tile.Construction.Prefix.ReaderBackwriteProducer.backwriteCell) =
      Position.translate vRet (cellPos cbCell) := by
  calc
    _ = Position.translate
        (Position.translate vQ (Tile.Construction.Prefix.PrefixReader.q6serDriver.origin r.length))
        Tile.Construction.Prefix.ReaderBackwriteProducer.backwriteCell := by
      funext a
      simp only [Position.translate_apply]
      ring
    _ = Position.translate (Position.translate vRet (pos 96 (-17) 14))
        Tile.Construction.Prefix.ReaderBackwriteProducer.backwriteCell := by rw [horigin]
    _ = _ := by
      funext a
      fin_cases a <;>
        simp
            [Position.translate_apply,
            Tile.Construction.Prefix.ReaderBackwriteProducer.backwriteCell,
          Tile.Checker.TreeStock.pos, cellPos, cbCell, pos] <;> ring

end Tile.Construction.Return.RetCutProducerJoin



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The parity changes exactly once between adjacent generations. -/
@[simp] theorem rowParity_succ (k : ℕ) : rowParity (k + 1) = (rowParity k).flip := rfl

/-- Each value digit occupies six stations in the encoded probe word. -/
theorem bitSymbols_length (ds : List Bool) :
    (ds.flatMap Tile.Construction.Prefix.ReaderWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Tile.Construction.Prefix.ReaderWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Tile.Construction.Prefix.ReaderWord.sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

/-- All generations contain the same number of probe stations. -/
theorem probeWord_row_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 6 * ds.length + 19 := by
  rw [probeWord_eq_cons_tail, List.length_cons, probeTail_length]

/-- The machine's initial word/chain coupling propagates to every generation
because decrement preserves the number of value digits. -/
theorem row_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeWord (rowWord ds k)).length = m + 2 := by
  rw [probeWord_row_length] at hlen ⊢
  exact hlen

/-- Under the machine coupling, the tail has exactly `m + 1` stations. -/
theorem tail_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeTail ds k).length = m + 1 := by
  have h := row_length_of_coupling m ds hlen k
  rw [probeWord_eq_cons_tail, List.length_cons] at h
  omega

/-- The chain parameter is fixed by the value-field length on the intended
machine domain; it is not an independent row-width parameter. -/
theorem coupling_iff (m : ℕ) (ds : List Bool) :
    (probeWord (rowWord ds 0)).length = m + 2 ↔ m = 6 * ds.length + 17 := by
  rw [probeRow_length]
  omega

/-- Template translation leaves the station-origin function unchanged. -/
theorem rowDriver_origin (n m : ℕ) (ds : List Bool) (k j : ℕ) :
    (rowDriver n m ds k).origin j = (probeDriver (rowParity k)).origin j :=
  Tile.Construction.Passes.Driver.Driver.offset_origin _ _

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Probe.RowTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM.TranslationDynamics

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-- Every state of the shifted prefix is the corresponding translated state. -/
@[simp] theorem shiftPrefix_state {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) (i : Fin (N + 1)) :
    (shiftPrefix v F).state i = shiftState S v (F.state i) := rfl

/-- Translating a pass's schedule is the schedule of the offset driver. -/
theorem offset_passSchedule (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (shiftPlacement S v) := by
  set_option backward.isDefEq.respectTransparency false in
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
        rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons,
            Tile.Construction.Passes.Driver.Driver.passSchedule_cons, List.map_append]
        have htail := ih (D.step s b)
        change (D.offset v).stationSchedule S s b w.length ++
            (D.offset v).passSchedule S (D.step s b) w = _
        rw [htail]
        congr 1
        simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.offset_placed, List.map_map]
        rfl

end Tile.Construction.Probe.RowTransport



end

-- source: Tile.Construction.Prefix.ReaderRetFrame
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRetFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderTriggerWord Tile.Construction.Prefix.ReaderTriggerRead

open Tile.Construction.Prefix.ReaderBackwriteProducer

open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowTransport

open Tile.Construction.Return.RetCutProducerJoin

/-- The delivered trigger leaves two fewer unread bits than the chain width.
The suffix is the separator's remaining 100 plus the delivered probe tail. -/
theorem triggerSuffix_length_add_two (M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    (triggerSuffix ds).length + 2 = M := by
  have hM := (coupling_iff M ds).mp hlen
  rw [triggerSuffix_length]
  omega

/-- The trigger station in the physical Q6SER frame is exactly the offset
required by q6_backwrite_eq_ret_cb. No independent origin premise is used. -/
theorem trigger_origin_eq_ret_offset (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    Position.translate (qFrame C) (q6serDriver.origin (triggerSuffix ds).length) =
      Position.translate (retBase C M) (pos 96 (-17) 14) := by
  have hr : ((triggerSuffix ds).length : ℤ) + 2 = (M : ℤ) := by
    exact_mod_cast triggerSuffix_length_add_two M ds hlen
  funext a
  fin_cases a <;>
    simp
        [qFrame, retBase, Position.translate_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply,
      q6serDriver, pos] <;> omega

/-- BACKWRITE's physical position is the B-corner reader in the chain frame.
This discharges the origin premise of the existing affine producer lemma. -/
theorem backwrite_eq_ret_cb (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    Position.translate (qFrame C)
      (Position.translate (q6serDriver.origin (triggerSuffix ds).length) backwriteCell) =
      Position.translate (retBase C M)
        (Tile.Construction.Return.Generated.cellPos
            Tile.Construction.Return.WinnerReturnForced.cbCell) :=
  q6_backwrite_eq_ret_cb (retBase C M) (qFrame C) (triggerSuffix ds)
    (trigger_origin_eq_ret_offset C M ds hlen)

end Tile.Construction.Prefix.ReaderRetFrame



end

-- source: Tile.Construction.Probe.RowProducers
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowProducers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowTransport

/-- Every cell of the reset head has an actual placement at the first column. -/
theorem reset_head_cell_mem (S : System 3 Label) (p : Parity) (r : ℕ) (c : Cell)
    (hc : c ∈ (resetHead p).map Entry.cell) :
    ∃ pl ∈ resetSchedule S p r, pl.position = cp (-(r : ℤ)) c := by
  obtain ⟨e, he, hec⟩ := List.mem_map.mp hc
  refine ⟨Move.toPlacement S (dec (atE (col (-(r : ℤ))) e)), ?_, ?_⟩
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr
      ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩)
  · change cp (-(r : ℤ)) e.cell = _
    rw [hec]

end Tile.Construction.Probe.RowProducers



end

-- source: Tile.Construction.Prefix.ReaderChainMaterial
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainMaterial

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver localMoves localMoves_fst order_parts)

open Tile.Construction.Chain.Chain

open Tile.Construction.Prefix.ReaderWord (qrun bitSym sepSym)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderTriggerRead (delivered_trigger_read)

open Tile.Construction.Prefix.ReaderBackwriteProducer (passSchedule_station_hits backwriteCell backwrite_mem)

open Tile.Construction.Prefix.ReaderRetFrame

open Tile.Construction.Probe.RowTransport (shiftPlacement offset_passSchedule)

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity tail_length_of_coupling rowDriver_origin)

open Tile.Construction.Probe.Word (probeWord rowWord)

open Tile.Construction.Probe.RowReset (posCell pgCells)

open Tile.Construction.Probe.RowsAllCuts (resetHeadGuard initialVacantReserve)

section Stations

variable {d : ℕ} {L : Type*} [DecidableEq L] (D : Driver d L)

end Stations

section Delivered

variable (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

end Delivered

section Coverage

variable (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

set_option backward.isDefEq.respectTransparency false in
/-- **Gate 2, RET reader.** The BACKWRITE of the delivered trigger writes the
RET B-corner reader `cbPos C M`. -/
theorem delivered_cb_hit (hfs : fs.length = 14)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ∃ pl ∈ qSchedule S C (deliveredWord d0 d1 mark c fs body ds), pl.position = cbPos C M := by
  obtain ⟨pl, hpl, hpos⟩ := passSchedule_station_hits q6serDriver S
    (deliveredWord d0 d1 mark c fs body ds) qInitial _
    (delivered_trigger_read d0 d1 mark c fs hfs body ds) backwriteCell backwrite_mem
  refine ⟨shiftPlacement S (qFrame C) pl, ?_, ?_⟩
  · unfold qSchedule qDriver
    rw [offset_passSchedule]
    exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  · change Position.translate (qFrame C) pl.position = cbPos C M
    rw [hpos]
    exact backwrite_eq_ret_cb C M ds hlen

end Coverage

end

end Tile.Construction.Prefix.ReaderChainMaterial



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Return.RetResidue
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Race (Race55Source.zp)

open Tile.Construction.Native.QT (rhoPow)

section Spelling

end Spelling

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) =
    (0, 0, -14) := by
  fin_cases d <;> rfl

/-- The lane's linear part for side `s` is the tile rotation of frame `2`. -/
theorem lane_rotP (s : Side) :
    (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition = rotP 2 s := by
  funext p
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [rotP, rhoPow, Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, opp]

end Lane

section Readers

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Readers

end Tile.Construction.Return.RetResidue



end

-- source: Tile.Construction.Reset.TailHead
section

set_option autoImplicit false

namespace Tile.Construction.Reset.TailHead

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory

theorem resetTail_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetTail p =
      (List.finRange 13).map (tailEntry p) ++ [forkEntry p true] := by
  cases p <;> rfl

theorem resetHead_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetHead p =
      (List.finRange 51).map (headEntry p) := by
  cases p <;> rfl

theorem tail_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    (renderEntry (tailEntry p i)).1 = (tailSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem head_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    (renderEntry (headEntry p i)).1 = (headSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem fork_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    (renderEntry (forkEntry p first)).1 =
      (forkSourceMove p first).1 := by
  cases first <;> cases p <;>
    funext axis <;> fin_cases axis <;> rfl

/-- Six-face equality for all thirteen actual serial tail occurrences.
The fourteenth numeric row is separately proved to be the first fork. -/
theorem tail_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    rawTail p i = Tile.Construction.Prefix.ProbeResetLN.faces (tailRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- All 51 actual head rows, including the last opposite-parity launch. -/
theorem head_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    rawHead p i = Tile.Construction.Prefix.ProbeResetLN.faces (headRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Both fork classes in the existing Probe source grammar. -/
theorem fork_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    rawFork p first = Tile.Construction.Prefix.ProbeResetLN.faces (forkRole p first) := by
  cases p <;> cases first <;> decide +kernel

/-- Ordered original 14-entry tail, not a fictitious 13-entry reset. -/
theorem numeric_tail_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetTail p).map renderEntry =
      (List.finRange 13).map (tailSourceMove p) ++
        [forkSourceMove p true] := by
  rw [resetTail_entries, List.map_append, List.map_map, List.map_singleton]
  have hs :
      (List.finRange 13).map (renderEntry ∘ tailEntry p) =
        (List.finRange 13).map (tailSourceMove p) := by
    apply List.map_congr_left
    intro i _
    exact Prod.ext (tail_position p i) (tail_numeric_spell p i)
  have hf : renderEntry (forkEntry p true) = forkSourceMove p true :=
    Prod.ext (fork_position p true) (fork_numeric_spell p true)
  rw [hs, hf]

theorem numeric_head_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetHead p).map renderEntry =
      (List.finRange 51).map (headSourceMove p) := by
  rw [resetHead_entries, List.map_map]
  apply List.map_congr_left
  intro i _
  exact Prod.ext (head_position p i) (head_numeric_spell p i)

theorem renderEntry_atE (v : Tile.Construction.Chain.Chain.Cell)
    (e : Tile.Construction.Chain.Chain.Entry) :
    renderEntry (Tile.Construction.Chain.Chain.atE v e) =
      translateMove (Tile.Construction.Chain.Chain.cellPos v) (renderEntry e) := by
  unfold renderEntry
  rw [Tile.Construction.Chain.Chain.dec_atE]
  rfl

theorem numeric_head_source_list_atE (v : Tile.Construction.Chain.Chain.Cell)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    ((Tile.Construction.Prefix.Q6serGen.resetHead p).map (Tile.Construction.Chain.Chain.atE v)).map
        renderEntry =
      ((List.finRange 51).map (headSourceMove p)).map
        (translateMove (Tile.Construction.Chain.Chain.cellPos v)) := by
  calc
    _ = ((Tile.Construction.Prefix.Q6serGen.resetHead p).map renderEntry).map
        (translateMove (Tile.Construction.Chain.Chain.cellPos v)) := by
      simp only [List.map_map, Function.comp_def, renderEntry_atE]
    _ = _ := by rw [numeric_head_source_list]

end

end Tile.Construction.Reset.TailHead



end

-- source: Tile.Construction.Native.ApexGeometryReduction
section

set_option autoImplicit false

namespace Tile.Construction.Native.ApexGeometryReduction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.IntakeSeparation (apexLocal)

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Native.ProbeTailLawU (refP5)

/-- Existing scale arithmetic supplies this bound uniformly, including n=0. -/
theorem native_height_lower (n : ℕ) : 16 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have h := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  change Tile.Construction.Model.Scale.passRows n + 16 ≤
      Tile.Construction.Model.Scale.heightR5 n at h
  omega

end Tile.Construction.Native.ApexGeometryReduction



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailCellSim

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem renderMove_fst (s : Fin 4) (L : List (PhysicalMove 3 String)) :
    (L.map (renderMove s)).map Prod.fst = L.map Prod.fst := by
  simp only [List.map_map, Function.comp_def, renderMove]

theorem tailMovesS_pos (s : Fin 4) (p : Parity) :
    (tailMovesS s p).map Prod.fst = (Tile.Construction.Probe.Reset.tailMoves p).map Prod.fst := by
  unfold tailMovesS Tile.Construction.Probe.Reset.tailMoves
  rw [renderMove_fst, ← Tile.Construction.Reset.TailHead.numeric_tail_source_list]
  simp only [mv, List.map_map, Function.comp_def]
  rfl

theorem headMovesS_pos (s : Fin 4) (p : Parity) (n : ℕ) :
    (headMovesS s p n).map Prod.fst = (Tile.Construction.Probe.Reset.headMoves p n).map
        Prod.fst := by
  have h := congrArg (List.map Prod.fst)
    (Tile.Construction.Reset.TailHead.numeric_head_source_list_atE (col (-(n : ℤ))) p)
  simp only [List.map_map, Function.comp_def] at h
  unfold headMovesS Tile.Construction.Probe.Reset.headMoves
  simp only [mv, atL, List.map_map, Function.comp_def]
  have e1 : ∀ x : Fin 51,
      (translateMove (cellPos (col (-(n : ℤ))))
        (renderMove s (Tile.Construction.Reset.TailHead.headSourceMove p x))).1 =
      (translateMove (cellPos (col (-(n : ℤ))))
        (Tile.Construction.Reset.TailHead.headSourceMove p x)).1 := fun _ => rfl
  simp only [e1]
  rw [← h]
  rfl

theorem placements_pos {S : System 3 String}
    {SN : System 3 Tile.Construction.Prefix.Q6serGen.Label}
    (L : List (PhysicalMove 3 String)) (LN : List (PhysicalMove 3
        Tile.Construction.Prefix.Q6serGen.Label))
    (h : L.map Prod.fst = LN.map Prod.fst) :
    (L.map (Move.toPlacement S)).map (·.position) =
      (LN.map (Move.toPlacement SN)).map (·.position) := by
  simpa only [List.map_map, Function.comp_def, Move.toPlacement_position] using h

/-- **The structural reset has the cells of the numeric reset.** -/
theorem resetScheduleS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (p : Parity) (n : ℕ) :
    (resetScheduleS S s p n).map (·.position) =
      (Tile.Construction.Probe.Reset.resetSchedule SN p n).map (·.position) := by
  unfold resetScheduleS Tile.Construction.Probe.Reset.resetSchedule
  simp only [List.map_append]
  rw [placements_pos _ _ (tailMovesS_pos s p), placements_pos _ _ (headMovesS_pos s p n)]
  congr 2
  exact (resetSim s p n).passSchedule_positions S SN true _

theorem resetScheduleAtS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (v : Position 3) (s : Fin 4) (p : Parity) (r : ℕ) :
    (resetScheduleAtS S v s p r).map (·.position) =
      (Tile.Construction.Probe.RowLedger.resetScheduleAt SN v p r).map (·.position) := by
  unfold resetScheduleAtS Tile.Construction.Probe.RowLedger.resetScheduleAt
  have h := congrArg (List.map (Position.translate v)) (resetScheduleS_positions S SN s p r)
  simpa only [List.map_map, Function.comp_def] using h

end Tile.Construction.Probe.TailSim



end

-- source: Tile.Construction.Probe.TailSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSchedule

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Probe.TailSim

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Model.PayloadScale (r5C r5M)

noncomputable section

theorem sourceState_pInitial :
    Tile.Construction.Passes.Lift.ProbeState.sourceState
        Tile.Construction.Prefix.Q6serGen.pInitial =
        Tile.Construction.Prefix.ProbeState.State.head := rfl

theorem rowSchedule_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) (w : List Bool) :
    ((rowDriverS s n m ds k).passSchedule S Tile.Construction.Prefix.ProbeState.State.head w).map
        (·.position) =
      ((Tile.Construction.Probe.RowFrame.rowDriver n m ds k).passSchedule SN
          Tile.Construction.Prefix.Q6serGen.pInitial w).map
        (·.position) := by
  rw [← sourceState_pInitial]
  exact (rowSim s n m ds k).passSchedule_positions S SN Tile.Construction.Prefix.Q6serGen.pInitial w

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Probe.TailSchedule



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- `Tile.Construction.Return.RetResidue.retLane_claim` with the explicit race centre. -/
theorem retLane_claim_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (b : Position 2) (s : Fin 4) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ (claimPos (M + 1) m) =
      at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14) := by
  show Tile.Construction.Intake.Lane.laneCell n (incoming b s) _ = _
  unfold Tile.Construction.Intake.Lane.laneCell Tile.Construction.Intake.Lane.lanePt
  rw [(destination_incoming b s).1]
  congr 1
  rw [← Tile.Construction.Return.RetResidue.rotSide_vertical (incoming b s).2]
  congr 1
  simp only [claimPos, retBase, Position.translate, cellPos, addCell, aAnchor, claimCell,
    claimEntry, Entry.cell, gX, gY, Pi.add_apply, Tile.Construction.Return.Generated.pos,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; push_cast; linarith
  · simp only; linarith
  · simp only; norm_num

/-- `Tile.Construction.Return.RetResidue.retLane_eq_retFrame` with the explicit race centre. -/
theorem retLane_eq_retFrame_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n)
    (hm : (m : ℤ) = hz n) (b : Position 2) (s : Fin 4) (p : Position 3) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ p =
      (retFrame (at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14)) 2 s
          (M + 1) m).ρ p := by
  have hp : p = Position.translate (p - claimPos (M + 1) m) (claimPos (M + 1) m) := by
    simp [Position.translate]
  conv_lhs => rw [hp, (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).lin,
      retLane_claim_at n hC hm b s]
  show Position.translate ((Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L
      (p - claimPos (M + 1) m)) _ =
    Position.translate _ (rotP 2 s p - rotP 2 s (claimPos (M + 1) m))
  have hL : (Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L = rotP 2 s :=
      Tile.Construction.Return.RetResidue.lane_rotP s
  rw [hL]
  have hadd := rotP_add 2 s (p - claimPos (M + 1) m) (claimPos (M + 1) m)
  rw [sub_add_cancel] at hadd
  rw [hadd]
  simp only [Position.translate]
  abel

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
        context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      Tile.Construction.Intake.Lane.lanePt
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  rfl

/-- The claim site is the centred point `(0,0,-14)`. -/
theorem claim_at (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (0, 0, -14) :=
  context_centre_at context

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Tower.EntryAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.EntryAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- A source registered in a tower of height `rank c` is the source of a registration strictly
earlier than `c` (the unfolded `SeenBefore (prevOf T c hc)`). -/
theorem seen_of_reg (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    {s : AuthSource code hcode hseed} (h : Reg T s) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      (prevOf T c hc a ha).source = s := by
  obtain ⟨a, ha, hs⟩ := h
  exact ⟨a, hc ▸ ha, hs⟩

/-- **The edge data of every tower registration.** -/
theorem back (T : Tower raw n) (a : history.NonseedOccurrence) (ha : history.rank a < n) :
    (∃ x, (raw.parent a).atom.ref = .seed x ∧
      (T.1 a ha).source.Initial (raw.parent a).atom.ref (.birth (history.rank a))) ∨
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank a),
      AuthSourceEdge (.birth (history.rank a)) (T.1 p (lt_trans hp ha)).source
        (T.1 a ha).source := by
  obtain ⟨-, hs, hb⟩ := (T.2 a ha).2.1
  cases href : (raw.parent a).atom.ref with
  | seed x =>
    left
    refine ⟨x, rfl, ?_⟩
    have h := hs x href
    rw [href] at h
    exact h
  | birth m =>
    right
    obtain ⟨p, hp, -, he⟩ := hb m href
    exact ⟨p, hp, he⟩

section Receiver

variable {ctx : ReceiverContext code}

/-- Phase bounds: probe rows are at most `height`, reset rows below it. -/
theorem rPhase_bound (R : ReceiverRole hcode hseed ctx) :
    (∀ r i, R = .probe r i → r.val ≤ ctx.height) ∧ (∀ r i, R = .reset r i → r.val <
        ctx.height) := by
  refine ⟨fun r i _ => Nat.lt_succ_iff.mp r.isLt, fun r i _ => r.isLt⟩

/-- **The keys determine the role.** -/
theorem key_inj {R R' : ReceiverRole hcode hseed ctx} (hp : rPhase R' = rPhase R)
    (hc : rCol R' = rCol R) (hi : rIdx R' = rIdx R) : R' = R := by
  have hb' := rPhase_bound R'
  have hb := rPhase_bound R
  cases R' with
  | q6 c' i' =>
    cases R with
    | q6 c i =>
      simp only [rCol, rIdx] at hc hi
      obtain rfl : c' = c := Fin.ext hc
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | chain i' =>
    cases R with
    | chain i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | probe r' i' =>
    have hr' := hb'.1 r' i' rfl
    cases R with
    | probe r i =>
      simp only [rPhase, rIdx] at hp hi
      obtain rfl : r' = r := Fin.ext (by omega)
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | reset r' i' =>
    have hr' := hb'.2 r' i' rfl
    cases R with
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i =>
      simp only [rPhase, rIdx] at hp hi
      obtain rfl : r' = r := Fin.ext (by omega)
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | _ => (try simp only [rPhase] at hp) <;> omega
  | apex i' =>
    cases R with
    | apex i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | claim =>
    cases R with
    | claim => rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | ret i' =>
    cases R with
    | ret i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega
  | cd i' =>
    cases R with
    | cd i =>
      simp only [rIdx] at hi
      obtain rfl : i' = i := Fin.ext hi
      rfl
    | probe r i => have := hb.1 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | reset r i => have := hb.2 r i rfl; (try simp only [rPhase] at hp) <;> omega
    | _ => (try simp only [rPhase] at hp) <;> omega

/-- `q6 0 0` is the minimum of the order. -/
theorem not_before_q6_zero {R' : ReceiverRole hcode hseed ctx}
    {c : Fin ctx.original.bits.length} {i : Fin (ctx.q6Moves c).length}
    (hc : c.val = 0) (hi : i.val = 0) : ¬ RBefore R' (.q6 c i) := by
  intro h
  (try simp only [RBefore, rPhase, rCol, rIdx, hc, hi, true_and, and_true, true_or, or_true]
          at h) <;> omega

/-- **Every receiver edge is a cover of the source order.** -/
theorem edge_cover {R₀ R : ReceiverRole hcode hseed ctx} (e : ReceiverEdge R₀ R)
    (R' : ReceiverRole hcode hseed ctx) (h : RBefore R' R) : R' = R₀ ∨ RBefore R' R₀ := by
  have hb := rPhase_bound R'
  -- keys equal ⇒ equal
  suffices hk : (rPhase R' = rPhase R₀ ∧ rCol R' = rCol R₀ ∧ rIdx R' = rIdx R₀) ∨
      RBefore R' R₀ by
    rcases hk with ⟨h1, h2, h3⟩ | hk
    · exact Or.inl (key_inj h1 h2 h3)
    · exact Or.inr hk
  cases e with
  | q6 c i j next =>
    ((
        ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                  at h ⊢) <;> omega)))
  | q6Column c d i j column last first =>
    cases R' with
    | q6 c' i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hcc : c'.val = c.val
      · obtain rfl : c' = c := Fin.ext hcc
        have := i'.isLt
        omega
      · omega
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | q6Chain c i j column last first =>
    cases R' with
    | q6 c' i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      have := c'.isLt
      by_cases hcc : c'.val = c.val
      · obtain rfl : c' = c := Fin.ext hcc
        have := i'.isLt
        omega
      · omega
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | chain i j next =>
    cases R' <;> ((
                     ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                               at h ⊢) <;> omega)))
  | chainProbe i row j last zero first =>
    cases R' with
    | chain i' =>
      have := i'.isLt
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | probe row i j next =>
    cases R' with
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | probeReset row reset i j same last first =>
    cases R' with
    | probe r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hrr : r.val = row.val
      · obtain rfl : r = row := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | reset row i j next =>
    cases R' with
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | resetProbe reset row i j next last first =>
    cases R' with
    | probe r i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | reset r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      by_cases hrr : r.val = reset.val
      · obtain rfl : r = reset := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | probeApex row i apex terminal last first =>
    cases R' with
    | probe r i' =>
      simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true] at h ⊢
      have hr := hb.1 r i' rfl
      by_cases hrr : r.val = row.val
      · obtain rfl : r = row := Fin.ext hrr
        have := i'.isLt
        omega
      · omega
    | reset r i' =>
      have hr := hb.2 r i' rfl
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | apex i' =>
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | apex i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | claim i tip =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | apex i' =>
      have := i'.isLt
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | claimRet i first =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | ret i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | retCd i j last first =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | ret i' =>
      have := i'.isLt
      ((
          ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                    at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))
  | cd i j next =>
    cases R' with
    | probe r i' => have hr := hb.1 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | reset r i' => have hr := hb.2 r i' rfl; ((
                                                  ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                                                            at h ⊢) <;> omega)))
    | _ => ((
               ((try simp only [RBefore, rPhase, rCol, rIdx, true_and, and_true, true_or, or_true]
                         at h ⊢) <;> omega)))

/-- The parent registration of a registered receiver role other than `q6 0 0` is a receiver
role of the same context along a `ReceiverEdge`. -/
theorem receiver_parent (T : Tower raw n) (a : history.NonseedOccurrence)
    (ha : history.rank a < n) (R : ReceiverRole hcode hseed ctx)
    (hs : (T.1 a ha).source = .receiver ctx R) :
    (∃ (c : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves c).length),
      c.val = 0 ∧ i.val = 0 ∧ R = .q6 c i) ∨
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank a)
      (R₀ : ReceiverRole hcode hseed ctx),
      (T.1 p (lt_trans hp ha)).source = .receiver ctx R₀ ∧ ReceiverEdge R₀ R := by
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · left
    rw [hs] at hinit
    cases R with
    | q6 c i =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := hinit
      exact ⟨c, i, hc, hi, rfl⟩
    | _ => exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | receiver _ before _ edge => exact Or.inr ⟨p, hp, before, hps, edge⟩
    | outgoingReceiver before _ column index target last gate firstColumn first =>
      exact Or.inl ⟨column, index, firstColumn, first, rfl⟩

/-- **Receiver PathAnc.** Every role earlier than a registered role of the same receiver
context is registered. -/
theorem receiver_pathAnc_aux (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (R : ReceiverRole hcode hseed ctx), (T.1 a ha).source = .receiver ctx R →
      ∀ R' : ReceiverRole hcode hseed ctx, RBefore R' R → Reg T (.receiver ctx R') := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk R hs R' hR'
  rcases receiver_parent T a ha R hs with ⟨c, i, hc, hi, rfl⟩ | ⟨p, hp, R₀, hp0, edge⟩
  · exact (not_before_q6_zero hc hi hR').elim
  · rcases edge_cover edge R' hR' with rfl | hlt
    · exact ⟨p, _, hp0⟩
    · exact ih (history.rank p) (hk ▸ hp) p _ rfl R₀ hp0 R' hlt

theorem receiver_pathAnc (T : Tower raw n) (a : history.NonseedOccurrence)
    (ha : history.rank a < n) (R : ReceiverRole hcode hseed ctx)
    (hs : (T.1 a ha).source = .receiver ctx R)
    (R' : ReceiverRole hcode hseed ctx) (hR' : RBefore R' R) : Reg T (.receiver ctx R') :=
  receiver_pathAnc_aux T _ a ha rfl R hs R' hR'

/-- **Entry PathAnc.** For the next occurrence `c` (rank `n`, not yet in the tower) with a
receiver registration and its `EdgeData`, every role earlier than its role is the source of a
registration strictly earlier than `c` (the unfolded `SeenBefore (prevOf T c hc)`). -/
theorem entry_receiver_seen (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg) (R : ReceiverRole hcode hseed ctx)
    (hreg : reg.source = .receiver ctx R) (R' : ReceiverRole hcode hseed ctx)
    (hR' : RBefore R' R) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      (prevOf T c hc a ha).source = .receiver ctx R' := by
  obtain ⟨-, hseedC, hbirthC⟩ := hedge
  cases href : (raw.parent c).atom.ref with
  | seed x =>
    have hinit := hseedC x href
    rw [hreg] at hinit
    cases R with
    | q6 col i =>
      obtain ⟨-, -, -, -, -, -, -, -, hcol, hi⟩ := hinit
      exact (not_before_q6_zero hcol hi hR').elim
    | _ => exact (hinit : False).elim
  | birth m =>
    obtain ⟨p, hp, -, he⟩ := hbirthC m href
    rw [hreg] at he
    generalize hps : (prevOf T c hc p hp).source = ps at he
    cases he with
    | receiver _ before _ edge =>
      rcases edge_cover edge R' hR' with rfl | hlt
      · exact ⟨p, hp, hps⟩
      · exact seen_of_reg T c hc (receiver_pathAnc T p (hc ▸ hp) before hps R' hlt)
    | outgoingReceiver before _ column index target last gate firstColumn first =>
      exact (not_before_q6_zero firstColumn first hR').elim

end Receiver

end

end Tile.Construction.Tower.EntryAncestry



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at claim_at)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The claim (decoder centre) is the lane point `(32L+17, 17h+56, -14)`. -/
theorem claim_lane (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      context.place ![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] := by
  rw [claim_at, place_eq_at]
  have h : ((gX code.tiles.length +
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 0 + 1,
      gY code.tiles.length +
        (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 1 - 1,
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 2) :
        Tile.Construction.Model.Scale.Pt) = (0, 0, -14) := by
    simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  rw [h, Tile.Construction.Return.RetResidue.rotSide_vertical]

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

theorem height_pos (n : ℕ) : 1 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have := Tile.Construction.Native.ApexGeometryReduction.native_height_lower n
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Probe.EntryCover
section

set_option autoImplicit false

namespace Tile.Construction.Probe.EntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase entry_receiver_seen)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A cell of the numeric PROBE row schedule is the site of an actual PROBE role. -/
theorem probe_role_of_numeric (ctx : ReceiverContext code) (row : Fin (ctx.height+1))
    (point : Position 3)
    (hp : point ∈ ((Tile.Construction.Probe.RowFrame.rowDriver ctx.C ctx.M ctx.fields.ds
        row.val).passSchedule
      Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Prefix.Q6serGen.pInitial
        (true :: Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val)).map
            (·.position)) :
    ∃ i : Fin (ctx.probeMoves hcode hseed row).length,
      ((ctx.probeMoves hcode hseed row).get i).1 = ctx.place point := by
  rw [← Tile.Construction.Probe.TailSchedule.rowSchedule_positions (simulator code hcode hseed)
      Tile.Construction.Native.ProbeTailLawU.refP5
    ctx.side] at hp
  obtain ⟨pl, hpl, hpos⟩ := List.mem_map.mp hp
  have hm : (ctx.place pl.position, pl.tile) ∈ ctx.probeMoves hcode hseed row := by
    unfold ReceiverContext.probeMoves
    exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, hpos]⟩

/-- A cell of the numeric reset schedule of a row is the site of an actual RESET role. -/
theorem reset_role_of_numeric (ctx : ReceiverContext code) (row : Fin ctx.height)
    (point : Position 3)
    (hp : point ∈ (Tile.Construction.Probe.RowLedger.resetScheduleAt
        Tile.Construction.Native.ProbeTailLawU.refP5
      (Tile.Construction.Probe.RowFrame.rowOffset ctx.C ctx.M ctx.fields.ds row.val)
      (Tile.Construction.Probe.RowFrame.rowParity row.val)
      (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val).length).map (·.position)) :
    ∃ i : Fin (ctx.resetMoves hcode hseed row).length,
      ((ctx.resetMoves hcode hseed row).get i).1 = ctx.place point := by
  rw [← Tile.Construction.Probe.TailSim.resetScheduleAtS_positions (simulator code hcode hseed)
      Tile.Construction.Native.ProbeTailLawU.refP5 _
    ctx.side] at hp
  obtain ⟨pl, hpl, hpos⟩ := List.mem_map.mp hp
  have hm : (ctx.place pl.position, pl.tile) ∈ ctx.resetMoves hcode hseed row := by
    unfold ReceiverContext.resetMoves
    exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, hpos]⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A permitted earlier receiver role at the need site is an actual recipe whose writer is
registered strictly before the entry. -/
theorem receiver_cover_of_before {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (R : ReceiverRole hcode hseed ctx)
    (hreg : reg.source = .receiver ctx R) (phase : ReceiverPhase ctx) (need : Need)
    (R' : ReceiverRole hcode hseed ctx) (hallowed : receiverWriter phase R')
    (hbefore : RBefore R' R) (hsite : R'.move.1 = need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx phase) need) := by
  obtain ⟨a, ha, hs⟩ := entry_receiver_seen T c hc reg hedge R hreg R' hbefore
  exact ⟨{ recipe := .receiver ctx phase need R' hallowed hsite
           writer := fun s hs' => by
             change some (AuthSource.receiver ctx R') = some s at hs'
             cases hs'
             exact ⟨a, ha, hs⟩
           auxiliary := fun s hs' => by
             change s ∈ ([] : List (AuthSource code hcode hseed)) at hs'
             simp only [List.not_mem_nil] at hs' }⟩

end

end Tile.Construction.Probe.EntryCover



end

-- source: Tile.Construction.Reset.EntryCover
section

set_option autoImplicit false

namespace Tile.Construction.Reset.EntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase)

open Tile.Construction.Probe.EntryCover

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem probe_origin_eq (p : Tile.Construction.Prefix.Q6serGen.Parity) (j : ℕ) :
    (Tile.Construction.Probe.Probe.probeDriver p).origin j = pos (-32 * (j : ℤ)) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases a <;> simp [Tile.Construction.Probe.Probe.probeDriver, pos] <;> ring

theorem row_hit_pos (C M : ℕ) (ds : List Bool) (k j : ℕ) (c0 : Position 3) :
    Position.translate ((Tile.Construction.Probe.RowFrame.rowDriver C M ds k).origin j)
        (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset C M ds k) c0) =
      Position.translate (Tile.Construction.Probe.RowFrame.rowOffset C M ds k)
        (Position.translate (pos (-32 * (j : ℤ)) 0 0) c0) := by
  rw [Tile.Construction.Probe.RowFrame.rowDriver_origin, probe_origin_eq]
  funext a
  simp only [Position.translate_apply]
  ring

/-- A cell of every PROBE6 template, in the row frame, is written at every station of the
actual numeric row. -/
theorem row_template_hit (C M : ℕ) (ds : List Bool) (k : ℕ) (c0 : Position 3)
    (hbase : ∀ s b, c0 ∈ ((Tile.Construction.Probe.Probe.probeDriver
        (Tile.Construction.Probe.RowFrame.rowParity k)).template
      s b).map Prod.fst)
    (j : ℕ) (hj : j ≤ (Tile.Construction.Probe.RowFrame.probeTail ds k).length) :
    Position.translate (Tile.Construction.Probe.RowFrame.rowOffset C M ds k)
        (Position.translate (pos (-32 * (j : ℤ)) 0 0) c0) ∈
      ((Tile.Construction.Probe.RowFrame.rowDriver C M ds k).passSchedule
          Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Prefix.Q6serGen.pInitial
        (true :: Tile.Construction.Probe.RowFrame.probeTail ds k)).map (·.position) := by
  have hc : ∀ s b, Position.translate (Tile.Construction.Probe.RowFrame.rowOffset C M ds k) c0 ∈
      ((Tile.Construction.Probe.RowFrame.rowDriver C M ds k).template s b).map Prod.fst := by
    intro s b
    obtain ⟨m, hm, hmc⟩ := List.mem_map.mp (hbase s b)
    refine List.mem_map.mpr
      ⟨Tile.Checker.FiniteSingletonTrace.translateMove (Tile.Construction.Probe.RowFrame.rowOffset C
          M ds k) m,
        ?_, ?_⟩
    · show _ ∈ ((Tile.Construction.Probe.Probe.probeDriver
        (Tile.Construction.Probe.RowFrame.rowParity k)).template s b).map
        (Tile.Checker.FiniteSingletonTrace.translateMove (Tile.Construction.Probe.RowFrame.rowOffset
            C M ds k))
      exact List.mem_map.mpr ⟨m, hm, rfl⟩
    · show Position.translate _ m.1 = _
      rw [hmc]
  obtain ⟨pl, hpl, hpos⟩ := Tile.Construction.Probe.GuideProducer.passSchedule_hits
    (Tile.Construction.Probe.RowFrame.rowDriver C M ds k)
        Tile.Construction.Native.ProbeTailLawU.refP5 _ hc
    (true :: Tile.Construction.Probe.RowFrame.probeTail ds k)
        Tile.Construction.Prefix.Q6serGen.pInitial j
    (by simp only [List.length_cons]; omega)
  rw [← row_hit_pos]
  exact List.mem_map.mpr ⟨pl, hpl, hpos⟩

theorem guide_base (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.Q6serGen.PState) (b : Bool) :
    pos 31 8 6 ∈ ((Tile.Construction.Probe.Probe.probeDriver p).template s b).map Prod.fst :=
  Tile.Construction.Probe.GuideProducer.probe_guide_mem p s b

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Reset.EntryCover



end

-- source: Tile.Construction.Return.RetEntryCover
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetEntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase)

open Tile.Construction.Probe.EntryCover Tile.Construction.Reset.EntryCover

open Tile.Checker.TreeStock (pos)

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The RET frame is the receiver lane translated by `retBase`. -/
theorem retFrame_place (ctx : ReceiverContext code) (p : Position 3) :
    (ctx.retFrame hcode hseed).ρ p = ctx.place (Position.translate
      (Tile.Construction.Prefix.ReaderRetFrame.retBase (Tile.Construction.Model.PayloadScale.r5C
          code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)) p) := by
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    Tile.Construction.Intake.ReceiverCube.receiverM_eq,
        Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
  rw [Tile.Construction.Intake.ReceiverCube.context_centre_at,
    ← Tile.Construction.Intake.ReceiverCube.retLane_eq_retFrame_at code.tiles.length
      (Tile.Construction.Intake.ReceiverCube.hC_r5 code.tiles.length) rfl]
  rfl

theorem ctxC (ctx : ReceiverContext code) :
    ctx.C = Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
  simp only [ReceiverContext.C, Tile.Construction.Intake.ReceiverCube.receiverC_eq]

theorem ctxM (ctx : ReceiverContext code) :
    ctx.M = Tile.Construction.Model.PayloadScale.r5M code.tiles.length := by
  simp only [ReceiverContext.M, Tile.Construction.Intake.ReceiverCube.receiverM_eq]

theorem ctxH (ctx : ReceiverContext code) :
    ctx.height = Tile.Construction.Model.Scale.heightR5 code.tiles.length := by
  simp only [ReceiverContext.height, Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]

theorem tailLen (ctx : ReceiverContext code) (k : ℕ) :
    (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds k).length = ctx.M + 1 :=
  Tile.Construction.Probe.RowFrame.tail_length_of_coupling ctx.M ctx.fields.ds
      ctx.fields.probe_length k

/-- A head-mark cell `c` of the reset of row `k` is the site of an actual RESET role. -/
theorem reset_mark_role (ctx : ReceiverContext code) (row : Fin ctx.height)
    (c : Tile.Construction.Chain.Chain.Cell)
    (hc : c ∈ (Tile.Construction.Prefix.Q6serGen.resetHead
        (Tile.Construction.Probe.RowFrame.rowParity row.val)).map
      Tile.Construction.Chain.Chain.Entry.cell) :
    ∃ i : Fin (ctx.resetMoves hcode hseed row).length,
      ((ctx.resetMoves hcode hseed row).get i).1 = ctx.place
        (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset ctx.C ctx.M ctx.fields.ds
            row.val)
          (Tile.Construction.Chain.Chain.cp (-((Tile.Construction.Probe.RowFrame.probeTail
              ctx.fields.ds row.val).length : ℤ)) c)) := by
  obtain ⟨pl, hpl, hpos⟩ := Tile.Construction.Probe.RowProducers.reset_head_cell_mem
      Tile.Construction.Native.ProbeTailLawU.refP5
    (Tile.Construction.Probe.RowFrame.rowParity row.val)
        (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val).length c hc
  apply reset_role_of_numeric ctx row
  refine List.mem_map.mpr ⟨⟨Position.translate
    (Tile.Construction.Probe.RowFrame.rowOffset ctx.C ctx.M ctx.fields.ds row.val) pl.position,
        pl.tile⟩, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  · show Position.translate _ pl.position = _
    rw [hpos]

/-- **Static RET writer classification.** Every RET blocker site is the cell of an actual
receiver role permitted to write a RET need, of an earlier receiver phase. -/
theorem ret_point (ctx : ReceiverContext code) (cell : ℤ × ℤ × ℤ)
    (hcell : cell ∈ Tile.Construction.Return.WinnerReturnForced.blockers ctx.retWidth ctx.height) :
    ∃ R : ReceiverRole hcode hseed ctx, receiverWriter .ret R ∧
      rPhase R < 2 * ctx.height + 5 ∧
      R.move.1 = (ctx.retFrame hcode hseed).ρ (pos cell.1 cell.2.1 cell.2.2) := by
  rw [retFrame_place]
  have hC := ctxC ctx
  have hM := ctxM ctx
  have hH := ctxH ctx
  have hL := Tile.Construction.Intake.ReceiverCube.hC_r5 code.tiles.length
  have hpos1 := Tile.Construction.Intake.OwnIntakeRet.height_pos code.tiles.length
  unfold Tile.Construction.Return.WinnerReturnForced.blockers
      Tile.Construction.Return.WinnerReturnForced.blockersA
      Tile.Construction.Return.WinnerReturnForced.blockersB at hcell
  simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    Tile.Construction.Return.WinnerReturnForced.mem_famA,
        Tile.Construction.Return.WinnerReturnForced.mem_famB] at hcell
  rcases hcell with (hclaim | ⟨i, hi, t, rfl, rfl⟩ | hca) | ⟨g, hg, t, rfl, rfl⟩ | hcb
  · -- the claim
    subst hclaim
    refine ⟨.claim, trivial, by simp only [rPhase]; omega, ?_⟩
    rw [Tile.Construction.Intake.OwnIntakeRet.claim_lane]
    congr 1
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
        Tile.Construction.Return.Generated.claimEntry,
            Tile.Construction.Return.Generated.Entry.cell,
        ReceiverContext.retWidth, Tile.Construction.Chain.RetentionHome.hz,
            Position.translate_apply, pos,
        Tile.Construction.Return.Generated.cellPos, hM, hH] <;> omega
  · -- the guides of the last PROBE row
    have hiM : i < ctx.M + 1 := hi
    obtain ⟨j, hj⟩ : ∃ j, j + i = ctx.M + 1 := ⟨ctx.M + 1 - i, by omega⟩
    have h := row_template_hit ctx.C ctx.M ctx.fields.ds ctx.height (pos 31 8 6) (guide_base _)
      j (by rw [tailLen]; omega)
    obtain ⟨k, hk⟩ := probe_role_of_numeric (hcode := hcode) (hseed := hseed) ctx
      ⟨ctx.height, Nat.lt_succ_self _⟩ _ h
    refine ⟨.probe _ k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    have hT := tailLen ctx ctx.height
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
        Tile.Construction.Return.WinnerReturnForced.saNext,
            Tile.Construction.Probe.RowFrame.rowOffset, Position.translate_apply, pos,
        Tile.Construction.Return.Generated.cellPos, hT, hC, hM] <;> omega
  · -- caCell at `a_0`: the first head mark of RESET row `h-1`
    subst hca
    obtain ⟨h', hh'⟩ : ∃ h', ctx.height = h' + 1 := ⟨ctx.height - 1, by omega⟩
    obtain ⟨k, hk⟩ := reset_mark_role (hcode := hcode) (hseed := hseed) ctx
      ⟨h', by omega⟩ (-1, 25, 4) (Tile.Construction.Probe.Reset.writes_mem _).2.2.1
    refine ⟨.reset _ k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    have hT := tailLen ctx h'
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
        Tile.Construction.Return.WinnerReturnForced.caCell,
            Tile.Construction.Probe.RowFrame.rowOffset, Position.translate_apply, pos,
        Tile.Construction.Return.Generated.cellPos, Tile.Construction.Chain.Chain.cp,
            Tile.Construction.Chain.Chain.cellPos,
        Tile.Construction.Chain.Chain.addCell, Tile.Construction.Chain.Chain.col, hT, hC, hM,
            hh'] <;> omega
  · -- sbNext at `b_g`: the second head mark of RESET row `g`
    obtain ⟨k, hk⟩ := reset_mark_role (hcode := hcode) (hseed := hseed) ctx
      ⟨g, hg⟩ (-1, 21, -1) (Tile.Construction.Probe.Reset.writes_mem _).2.2.2
    refine ⟨.reset _ k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    have hT := tailLen ctx g
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.bAnchor,
        Tile.Construction.Return.WinnerReturnForced.sbNext,
            Tile.Construction.Probe.RowFrame.rowOffset, Position.translate_apply, pos,
        Tile.Construction.Return.Generated.cellPos, Tile.Construction.Chain.Chain.cp,
            Tile.Construction.Chain.Chain.cellPos,
        Tile.Construction.Chain.Chain.addCell, Tile.Construction.Chain.Chain.col, hT, hC,
            hM] <;> omega
  · -- cbCell: the Q6SER BACKWRITE
    subst hcb
    obtain ⟨pl, hpl, hpos⟩ := Tile.Construction.Prefix.ReaderChainMaterial.delivered_cb_hit
        Tile.Construction.Native.ProbeTailLawU.refP5 ctx.C ctx.M
      ctx.fields.d0 ctx.fields.d1 ctx.fields.mark ctx.fields.counter0 ctx.fields.fields
      ctx.fields.body ctx.fields.ds ctx.fields.fields_length ctx.fields.probe_length
    obtain ⟨col, k, hk⟩ := q6_role_of_delivered (hcode := hcode) (hseed := hseed) ctx _ pl hpl hpos
    refine ⟨.q6 col k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    rw [Tile.Construction.Prefix.ReaderChainMaterial.cbPos, hC, hM]
    rfl

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Every RET need of an actual RET registration has an actual source recipe**, with the
unchanged need index. -/
theorem ret_entry_cover_proof {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (index : Fin (ctx.retMoves hcode hseed).length)
    (hreg : reg.source = .receiver ctx (.ret index))
    (i : Fin (needs hcode hseed (.receiver ctx .ret)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx .ret)
      ((needs hcode hseed (.receiver ctx .ret)).get i)) := by
  have member := List.get_mem (needs hcode hseed (.receiver ctx .ret)) i
  generalize (needs hcode hseed (.receiver ctx .ret)).get i = need at member ⊢
  have listed : need ∈ (Tile.Construction.Return.WinnerReturnForced.blockers ctx.retWidth
      ctx.height).map
      (fun cell => (⟨.cut, (ctx.retFrame hcode hseed).ρ (pos cell.1 cell.2.1 cell.2.2)⟩ :
                      Need)) := by
    simpa only [needs, receiverNeeds] using member
  obtain ⟨cell, hcell, rfl⟩ := List.mem_map.mp listed
  obtain ⟨R, hallowed, hphase, hsite⟩ := ret_point (hcode := hcode) (hseed := hseed) ctx cell hcell
  exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ R hallowed
    (Or.inl (by simp only [rPhase] at hphase ⊢; omega)) hsite

end

end Tile.Construction.Return.RetEntryCover



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.RetEntryCover in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Cbp.MaterialStep in
open Tile.Construction.Tower.EntryAncestry (RBefore rPhase) in
open Tile.Checker.TreeStock (pos) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (index : Fin (ctx.retMoves hcode hseed).length)
    (hreg : reg.source = .receiver ctx (.ret index))
    (i : Fin (needs hcode hseed (.receiver ctx .ret)).length),
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx .ret)
      ((needs hcode hseed (.receiver ctx .ret)).get i)) :=
  @Tile.Construction.Return.RetEntryCover.ret_entry_cover_proof
end
