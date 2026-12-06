-- Prove2me | Definitions.hex_e7.hex_8f.Def_Tile_Construction_Seed_Seed_grp
-- name    : Tile_Construction_Seed_Seed_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T00:56:07.276309+00:00
-- url     : https://prove2.me/theorems/e78f9387-7ed9-4df3-81d3-c6d4f96ac5e8
-- title:
--   Seed.Seed and 4 more modules
-- statement:
--   Definition layer of 5 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Seed.Input`, `Tile.Construction.Seed.WordsPrimrec`, `Tile.Construction.Seed.CodeBuilderSeed`, `Tile.Construction.Seed.CodeBuilderSeedInput`, `Tile.Construction.Seed.Seed`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Input.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/WordsPrimrec.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/CodeBuilderSeed.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/CodeBuilderSeedInput.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Seed.lean

import Definitions.hex_a1.hex_47.Def_Tile_Construction_Platform_Platform_grp
import Definitions.hex_59.hex_41.Def_Tile_Construction_Seed_MacroSeedValid
import Definitions.hex_c5.hex_ea.Def_Tile_Construction_Seed_Inventory
import Definitions.hex_19.hex_7c.Def_Tile_Construction_Model_PayloadScale_grp
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Ext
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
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
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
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
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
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
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.System.IO
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Star.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.WithBot
import Mathlib.Tactic.Tauto
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

-- source: Tile.Construction.Seed.Input
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Input

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

/-- A record-part symbol as a `BodySymbol`. -/
def toBody : Sym → BodySymbol
  | Sym.B st dg => .boundary st dg
  | Sym.SEG l => .segment l
  | Sym.flag m em t => .flag (decide (m ≠ Mark.n)) (decide (m = Mark.f)) em t
  | Sym.D x => .direction x
  | _ => .segment false

/-- The symbol encodes as its `BodySymbol`. -/
def BodyOK (x : Sym) : Prop := encF x = bodySymbolBits (toBody x)

theorem bits_body (l : List Sym) (h : ∀ x ∈ l, BodyOK x) : bits l = bodyBits (l.map toBody) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [bits_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp [bodyBits]

theorem flagSyms_body (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark), ∀ x ∈ flagSyms L em t i ms, BodyOK x
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [BodyOK, encF, enc, toBody, bodySymbolBits]
      · exact flagSyms_body L em t (i + 1) ms x hx

theorem recsFrom_body (c : Content) (mk : Marks) :
    ∀ (a k : ℕ), ∀ x ∈ recsFrom c mk a k, BodyOK x
  | _, 0 => by simp [recsFrom]
  | a, k + 1 => by
      intro x hx
      simp only [recsFrom, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [recSyms, List.mem_cons, segsOf, List.mem_append, segSyms] at hx
        rcases hx with rfl | (((hx | hx) | hx) | hx)
        · simp [BodyOK, encF, enc, toBody, bodySymbolBits]
        all_goals
          rcases hx with rfl | hx
          · simp [BodyOK, encF, enc, toBody, bodySymbolBits]
          · exact flagSyms_body _ _ _ 0 _ x hx
      · exact recsFrom_body c mk (a + 1) k x hx

theorem bits_cnts (c : List (Bool × Bool)) :
    bits (c.map fun x => Sym.cnt x.1 x.2) = pairsIn c := by
  induction c with
  | nil => rfl
  | cons p c ih =>
      rw [List.map_cons, bits_cons, ih]
      simp [pairsIn, encF, bitSym]

theorem bits_cbSyms_none : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    bits (cbSyms none i cs) = fieldsIn (cs.map fun c => (false, c))
  | _, [] => by simp [cbSyms, fieldsIn]
  | i, c :: cs => by
      rw [cbSyms, bits_cons, bits_append, bits_cnts, bits_cbSyms_none (i + 1) cs]
      simp [fieldsIn, encF, sepSym]

/-- **A rendered word with clear counter marks is a delivered word.** -/
theorem bits_render_eq (c : Content) (mk : Marks) (hs : mk.sstar = none)
    (hb : mk.bstar = none) (hd : mk.bdag = none) (hdig : c.dig = (false, false))
    {c₀ : List (Bool × Bool)} {cs : List (List (Bool × Bool))} (hcb : c.cb = c₀ :: cs) :
    true :: bits (render c mk) =
      deliveredWord false false false c₀ (cs.map fun x => (false, x))
        ((Sym.B false false :: recsFrom c mk 1 c.n).map toBody) c.probe := by
  have hbody : bits (Sym.B false false :: recsFrom c mk 1 c.n) =
      bodyBits ((Sym.B false false :: recsFrom c mk 1 c.n).map toBody) := by
    apply bits_body
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [BodyOK, encF, enc, toBody, bodySymbolBits]
    · exact recsFrom_body c mk 1 c.n x hx
  have hP : bits (c.probe.map Sym.P) = probeBits c.probe := by
    induction c.probe with
    | nil => rfl
    | cons b l ih => rw [List.map_cons, bits_cons, ih]; simp [probeBits, encF, bitSym]
  have hcbits : bits (cbSyms none 0 c.cb) =
      sepSym false ++ pairsIn c₀ ++ fieldsIn (cs.map fun x => (false, x)) := by
    rw [hcb, cbSyms, bits_cons, bits_append, bits_cnts, bits_cbSyms_none]
    simp [encF, sepSym]
  simp only [render, preSyms, postSyms, hs, hb, hd, hdig, bits_append, bits_cons, bits_nil,
    List.cons_append, List.nil_append, hcbits, hP, deliveredWord, deliveredTail, counterBlock,
    probeTail, List.append_assoc, List.cons.injEq, true_and]
  rw [← hbody, bits_cons]
  simp [encF, enc, dirSym, sepSym, endSym]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The seed's first counter. -/
def seedC0 (n : ℕ) : List (Bool × Bool) := (seedCB n).headD []

/-- The seed's fourteen further counter fields. -/
def seedFields (n : ℕ) : List (Bool × List (Bool × Bool)) :=
  (seedCB n).tail.map fun x => (false, x)

/-- The seed word's `BodySymbol`s. -/
def seedBody (n r : ℕ) (d : Fin 4) : List BodySymbol :=
  (Sym.B false false :: recsFrom (seedContent code hcode n) (seedMarks r d) 1
    code.tiles.length).map toBody

theorem seedCB_cons (n : ℕ) : seedCB n = seedC0 n :: (seedCB n).tail := by
  have h : (seedCB n).length = 15 := by simp [seedCB, seedCounters_length]
  cases hc : seedCB n with
  | nil => rw [hc] at h; simp at h
  | cons x xs => simp [seedC0, hc]

/-- **The seed word is a delivered Q6SER word.** -/
theorem seedWord_eq_delivered (n r : ℕ) (d : Fin 4) :
    seedWord code hcode n r d =
      deliveredWord false false false (seedC0 n) (seedFields n) (seedBody code hcode n r d)
        (seedProbe n) :=
  bits_render_eq (seedContent code hcode n) (seedMarks r d) rfl rfl rfl rfl (seedCB_cons n)

theorem seedFields_length (n : ℕ) : (seedFields n).length = 14 := by
  simp [seedFields, seedCB, seedCounters_length]

/-- **The seed word as a delivered input** at the R5 parameters, for a code with `n`
tiles. -/
def seedInput (n r : ℕ) (d : Fin 4) (hn : code.tiles.length = n) :
    DeliveredInput (r5C n) (r5M n) where
  d0 := false
  d1 := false
  mark := false
  counter0 := seedC0 n
  fields := seedFields n
  body := seedBody code hcode n r d
  ds := seedProbe n
  fields_length := seedFields_length n
  digits_nonempty := by
    have := (widths_pos n).2
    intro h
    have h' := congrArg List.length h
    simp [seedProbe] at h'
    omega
  full_length := by
    rw [← seedWord_eq_delivered, seedWord_length code hcode n r d hn, r5C_add_two]
  probe_length := by
    rw [show Tile.Construction.Probe.Word.rowWord (seedProbe n) 0 = seedProbe n from rfl,
        Tile.Construction.Probe.Word.probeWord_length]
    simp [seedProbe, r5M]
    omega

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

/-- **The branch words**: branch `k` carries record `i₀ + 1` with `LIVE` on segment
`sideIdx k` (`d_k = -k`). -/
def r5SeedWords (n i₀ : ℕ) : Fin 4 → List Bool :=
  fun k => seedWord code hcode n (i₀ + 1) (sideIdx k)

theorem r5SeedWords_length (n i₀ : ℕ) (hn : code.tiles.length = n) (k : Fin 4) :
    (r5SeedWords code hcode n i₀ k).length = Tile.Construction.Model.Scale.wordLengthR5 n :=
  seedWord_length code hcode n _ _ hn

/-- **The branch mask** (the source analysis §1.3): branch `k` is emitted iff segment `sideIdx k`
(`d_k = -k`) of record `i₀ + 1` has a binding mark, i.e. tile `i₀` binds on that side
and the neighbour there has something to read. -/
def r5Mask (i₀ : ℕ) : Fin 4 → Bool :=
  fun k => (Tile.Construction.Select.CarriedWordSelection.codeTab code hcode (i₀ + 1)
              (sideIdx k)).any (· != Mark.n)

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Tile3 Edge)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming)

open Tile.Construction.Select.Select (Framed)

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

/-- The pre-delivered intake condition of `(b, s)`: its incoming edge leaves the seed
block `y₀` on an emitted side. -/
def SeedFed (y₀ : Macro) (i₀ : ℕ) (b : Macro) (s : Side) : Prop :=
  (incoming b s).1 = y₀ ∧ r5Mask code hcode i₀ (sideIdx (incoming b s).2) = true

instance (y₀ : Macro) (i₀ : ℕ) (b : Macro) (s : Side) : Decidable (SeedFed code hcode y₀ i₀ b s) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



end

-- source: Tile.Construction.Seed.WordsPrimrec
section

set_option autoImplicit false

namespace Tile.Construction.Seed.WordsPrimrec

open Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Seed.CarriedWordSelectionPrimrec

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.Construction.Select.SiteIndex (bits)

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Model.Scale.scaleR5

/-- `h(n)` at the fixed widths. -/
abbrev hgt (n : ℕ) : ℕ := Tile.Construction.Model.Scale.heightR5 n

/-- The seed content over the raw flag table. -/
def seedContentRaw (code : CanonicalTargetCode 2) (n : ℕ) : Content :=
  ⟨code.tiles.length, (false, false), seedCB n, codeTabRaw code, seedProbe n⟩

/-- The seed word over the raw flag table. -/
def seedWordRaw (code : CanonicalTargetCode 2) (n r : ℕ) (d : Fin 4) : List Bool :=
  true :: bits (render (seedContentRaw code n) (seedMarks r d))

/-- The target tile id of the first seed entry. -/
def headTileId (code : CanonicalTargetCode 2) : ℕ := (code.seed.headD (⟨[]⟩, 0)).2

/-- The branch words, read from raw data. -/
def wordsRaw (code : CanonicalTargetCode 2) (k : Fin 4) : List Bool :=
  seedWordRaw code code.tiles.length (headTileId code + 1) (sideIdx k)

/-- The productive-side mask, read from raw data. -/
def maskRaw (code : CanonicalTargetCode 2) (k : Fin 4) : Bool :=
  (codeTabRaw code (headTileId code + 1) (sideIdx k)).any (· != Mark.n)

end Tile.Construction.Seed.WordsPrimrec



end

-- source: Tile.Construction.Seed.CodeBuilderSeed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeed

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedGlue (mapTile)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

/-- The existing emitted macroseed, indexed by the actual code length. -/
noncomputable def codeSeedProgram (code : CanonicalTargetCode 2)
    (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L)
    (scalePred : ℕ) (decoder : List (Option ℕ)) (y₀ : Position 2)
    (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) : ProgramData :=
  r5ValidProgram scalePred decoder index ι code.tiles.length y₀ mask words

end Tile.Construction.Seed.CodeBuilderSeed



end

-- source: Tile.Construction.Seed.CodeBuilderSeedInput
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeedInput

open Tile.Geometry Tile.Simulation

/-- The unique entry of the target seed, with its equality to the entire seed.
No independent origin, tile identifier, or branch mask is supplied. -/
structure Input (code : CanonicalTargetCode 2) where
  entry : PositionCode × ℕ
  seed_eq : code.seed = [entry]

/-- Extract the unique entry from the headline's singleton-seed hypothesis.
The number of target tile types is unrestricted. -/
def ofSingleton (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) :
    Input code := by
  cases hs : code.seed with
  | nil => simp [hs] at hseed
  | cons e rest =>
    cases rest with
    | nil => exact ⟨e, hs⟩
    | cons e' rest => simp [hs] at hseed

namespace Input

variable {code : CanonicalTargetCode 2}

/-- The target seed's macroblock origin, with no fixed-origin restriction. -/
def origin (input : Input code) : Position 2 := input.entry.1.decode 2

/-- The target tile identifier carried by the sole seed entry. -/
def tileId (input : Input code) : ℕ := input.entry.2

/-- The productive-side mask compiled from the seed tile's binding table. -/
def mask (input : Input code) (hcode : code.Valid) : Fin 4 → Bool :=
  Tile.Construction.Seed.Input.r5Mask code hcode input.tileId

/-- The branch words use the actual number of target tile types. -/
def words (input : Input code) (hcode : code.Valid) : Fin 4 → List Bool :=
  Tile.Construction.Seed.Input.r5SeedWords code hcode code.tiles.length input.tileId

/-- Every compiled branch word has the length required by `codeDataOfSeed`.
This is the existing generic word-length theorem, specialized only by the
defining equality between the size parameter and the code length. -/
theorem words_length (input : Input code) (hcode : code.Valid) (k : Fin 4) :
    (input.words hcode k).length = Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length :=
  Tile.Construction.Seed.Input.r5SeedWords_length code hcode code.tiles.length input.tileId rfl k

end Input

end Tile.Construction.Seed.CodeBuilderSeedInput



end

-- source: Tile.Construction.Seed.Seed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Seed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] E N starInventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem runtime_glue_pos (a : Nat × Fin 4) :
    0 < Tile.Construction.Platform.Platform.platform.glue.strength (runtimeLabel a) :=
  Tile.Construction.Platform.Platform.glue_positive _

/-- Rebuild ids with U*'s own sorted index, keeping the emitted physical
seed construction, code length, origin, mask and words unchanged. -/
noncomputable def program (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) : ProgramData :=
  r5ValidProgram scalePred decoder Tile.Construction.Platform.Platform.tileIndex runtimeLabel n y₀
      mask words

end Tile.Construction.Seed.Seed



end


