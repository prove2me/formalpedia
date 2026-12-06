-- Prove2me | Definitions.hex_55.hex_40.Def_Tile_Construction_Passes_Out_PrefixEffect
-- name    : Tile_Construction_Passes_Out_PrefixEffect
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:45:28.48024+00:00
-- url     : https://prove2.me/theorems/55408248-a3e8-4ecc-a98d-a0cfbf64eba3
-- title:
--   Tile.Construction.Passes.Out.PrefixEffect
-- statement:
--   Installed OUT option paths are the deterministic OUT scan (transport W2, checker half).
--
--   Definition layer of module `Tile.Construction.Passes.Out.PrefixEffect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/PrefixEffect.lean

import Definitions.hex_98.hex_76.Def_Tile_Construction_Select_OutTable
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

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

/-- The machine of a data: states, keys and options (not the station shapes). -/
structure SameMachine (D D' : Data) : Prop where
  n_eq : D.n = D'.n
  key_eq : D.keyTable = D'.keyTable
  opt_eq : D.optTable = D'.optTable

end Tile.Construction.Passes.Out.PrefixEffect

namespace Tile.Construction.Passes.Out.PrefixEffect.SameMachine

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

variable {D D' : Data}

theorem keyOf_eq (h : SameMachine D D') (s : Nat) : D.keyOf s = D'.keyOf s := by
  unfold Data.keyOf; rw [h.key_eq]

theorem rows_eq (h : SameMachine D D') : D.rows = D'.rows := by
  unfold Data.rows Data.opts; rw [h.n_eq, h.opt_eq]

theorem symm (h : SameMachine D D') : SameMachine D' D :=
    ⟨h.n_eq.symm, h.key_eq.symm, h.opt_eq.symm⟩

/-- Installed option paths depend only on the machine. -/
theorem outputPath (h : SameMachine D D') {s t : Nat} {input out : List Bool}
    (p : OutputPath D s input out t) : OutputPath D' s input out t := by
  induction p with
  | nil s => exact .nil s
  | cons s b bs out t r hr hs hb hk _ ih =>
    exact .cons s b bs out t r (h.rows_eq ▸ hr) hs hb (h.keyOf_eq s ▸ hk) ih

end Tile.Construction.Passes.Out.PrefixEffect.SameMachine

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

/-- A row with exactly one option, targeting a marked state. -/
def detRow (mask : Nat) : List (Bool × Nat) → Bool
  | [o] => mask.testBit o.2
  | _ => false

/-- One linear pass over the key array and the option array (two rows per state): every
marked state of key `≥ 4` is a state of the machine with one option per read bit, each
targeting a marked state. -/
def detFrom (mask n : Nat) : Nat → List Nat → List (List (Bool × Nat)) → Bool
  | _, [], _ => true
  | s, k :: ks, rows =>
      (!mask.testBit s || decide (k < 4) ||
        (decide (s < n) && detRow mask (rows.getD 0 []) && detRow mask (rows.getD 1 []))) &&
      detFrom mask n (s + 1) ks (rows.drop 2)

/-- The determinism check of a data on a marked set. -/
def detCheck (D : Data) (mask : Nat) : Bool := detFrom mask D.n 0 D.keyTable D.optTable

theorem pick_false (D : Data) (s : Nat) (b : Bool) :
    D.pick s b false = (D.opts s b).getD 0 (false, 0) := by
  simp [Data.pick]

/-- The driver word of a bit list: every act `false`. -/
def lift (l : List Bool) : List (Bool × Bool) := l.map fun b => (b, false)

@[simp] theorem lift_nil : lift [] = [] := rfl

@[simp] theorem lift_cons (b : Bool) (l : List Bool) : lift (b :: l) = (b, false) :: lift l := rfl

theorem lift_append (l₁ l₂ : List Bool) : lift (l₁ ++ l₂) = lift l₁ ++ lift l₂ := by
  simp [lift]

theorem bitsF_eq_lift : ∀ w : List Sym, bitsF w = lift (w.flatMap encF)
  | [] => rfl
  | s :: w => by
    rw [bitsF_cons, List.flatMap_cons, lift_append, bitsF_eq_lift w]
    rfl

/-- The deterministic scan is active (key `≥ 4`) before each bit. -/
def ActiveRun (D : Data) : Nat → List Bool → Prop
  | _, [] => True
  | s, b :: bs => 4 ≤ D.keyOf s ∧ ActiveRun D (D.pick s b false).2 bs

/-- The deterministic scan through the balanced record view, checking key `≥ 4` before
each bit. -/
def actRunT (t : Tile.Checker.IndexTree.T Rec) : Nat → List Bool → Bool
  | _, [] => true
  | s, b :: bs => decide (4 ≤ keyT t s) && actRunT t ((optsT t s b).getD 0 (false, 0)).2 bs

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

/-- From every code, every admissible symbol of the alphabet keeps the scan active. -/
def activeScanB (t : Tile.Checker.IndexTree.T Rec) (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => alpha.all fun s => !adm x.1 s || actRunT t x.2 (encF s)

/-- From every final code, the end symbol `E` keeps the scan active before each of its bits. -/
def activeEndB (fin : σ → Bool) (t : Tile.Checker.IndexTree.T Rec) (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => !fin x.1 || actRunT t x.2 (encF Sym.E)

end Generic

/-- Successors of an active state through the balanced view (generator only). -/
def activeTargets (t : Tile.Checker.IndexTree.T Rec) (s : Nat) : List Nat :=
  if 4 ≤ keyT t s then (recAt t s).2.1.map Prod.snd ++ (recAt t s).2.2.map Prod.snd else []

/-- Worklist search from a seed (generator only; soundness never inspects it). -/
def search (next : Nat → List Nat) : Nat → List Nat → Nat → Nat
  | 0, _, mask => mask
  | _, [], mask => mask
  | fuel + 1, bit :: todo, mask =>
      let fresh := (next bit).filter fun b => !mask.testBit b
      search next fuel (fresh ++ todo) (fresh.foldl (fun m b => m ||| 2 ^ b) mask)

/-- The active closure of a start state, as a bit mask (generator only). -/
def activeMask (t : Tile.Checker.IndexTree.T Rec) (start : Nat) : Nat :=
  search (activeTargets t) 20000 [start] (2 ^ start)

/-- The final phase test of an OUT product state. -/
def finPh (g : Ph × (ℕ × OState)) : Bool := decide (g.1 = phFin)

/-- **The OUT check of a certified table** (`t` is the record tree of its data): the active
closure of the start is deterministic, the start is active, and every OUT code keeps the scan
active on each admissible symbol and, at the final phase, on `E`. -/
def outCheck (t : Tile.Checker.IndexTree.T Rec) (B : BFOutTable) : Bool :=
  let mask := activeMask t B.outStart
  detCheck B.base.data mask && mask.testBit B.outStart && decide (4 ≤ keyT t B.outStart) &&
    activeScanB (admG outAdm) outAlphabet t (outCodeOf B.outCode) &&
    activeEndB finPh t (outCodeOf B.outCode)

/-- **OutPathSemantic, table half.** Installed OUT option paths from `H.out` are the
deterministic scan; their active endpoints have only the deterministic row; the deterministic
scan is active along every framed carried word without `S*`; and it is installed wherever it
is active. -/
structure OutPrefixEffectFact (B : BFOutTable) : Prop where
  path_scan : ∀ (input out : List Bool) (t : Nat), OutputPath B.base.data B.outStart input out t →
    B.base.data.tableScan B.outStart (lift input) = (t, out)
  row_det : ∀ (input out : List Bool) (t : Nat), OutputPath B.base.data B.outStart input out t →
    4 ≤ B.base.data.keyOf t → ∀ r ∈ B.base.data.rows, r.s = t →
      (r.bp, r.t) = B.base.data.pick t r.b false
  word_active : ∀ (c : Content), Framed c → ∀ (mk : Marks), mk.sstar = none →
    ActiveRun B.base.data B.outStart (true :: (render c mk).flatMap encF)
  path_of_active : ∀ input : List Bool, ActiveRun B.base.data B.outStart input →
    OutputPath B.base.data B.outStart input
      (B.base.data.tableScan B.outStart (lift input)).2
      (B.base.data.tableScan B.outStart (lift input)).1

end Tile.Construction.Passes.Out.PrefixEffect


