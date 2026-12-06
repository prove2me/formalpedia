-- Prove2me | Definitions.hex_a7.hex_8d.Def_Tile_Construction_Align_PaceJ
-- name    : Tile_Construction_Align_PaceJ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:09:38.036577+00:00
-- url     : https://prove2.me/theorems/a78d524b-c13c-4c51-a750-1e9e7268751e
-- title:
--   Tile.Construction.Align.PaceJ
-- statement:
--   ALIGN and PACE in the joint system: the passes between SELECT's exit and FUP.
--
--   Definition layer of module `Tile.Construction.Align.PaceJ` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Align/PaceJ.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_1d.hex_e7.Def_Tile_Construction_Select_Table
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
import Init.Data.Option.Basic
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

namespace Tile.Construction.Align.PaceJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

section Sequence

/-- The key exposed by post-SELECT pass `i` (`i = 0 … n`): `stageKey j n (i + 1)`. -/
abbrev passKey (j n i : ℕ) : Key := stageKey j n (i + 1)

/-- The pass read by post-SELECT pass `i` is ALIGN exactly for `i ≤ j`. -/
theorem stageKey_pass_align {j n i : ℕ} (h : i ≤ j) : stageKey j n i = Key.ALIGN := by
  simp [stageKey, h]

theorem stageKey_pass_pace {j n i : ℕ} (h1 : j < i) (h2 : i ≤ n) : stageKey j n i = Key.PACE := by
  simp [stageKey, show ¬ i ≤ j by omega, h2]

end Sequence

namespace BFTableJ

variable (T : BFTable)

/-- The driver word of post-SELECT pass `i`. -/
abbrev phaseWord (c : Content) (lv : ℕ × Fin 4) (j i : ℕ) : List (Bool × Bool) :=
  bitsF (render c (stage lv j c.n i))

/-- The id of the key exposed by pass `i`. -/
def phaseKid (j n i : ℕ) : ℕ :=
  if i + 1 ≤ j then T.keyALIGN else if i + 1 ≤ n then T.keyPACE else T.keyFUP

theorem kid_passKey (j n i : ℕ) (hi : i ≤ n) : T.kid (passKey j n i) = some (phaseKid T j n i) := by
  rw [T.kid_stageKey j n (i + 1) (by omega)]
  rfl

/-- The table run of a word of the ALIGN alphabet ends on a key (pure). -/
theorem align_word_table (body : List Sym) (hb : ∀ s ∈ body, s ∈ alignAlphabet)
    (hph : PhRun ph0 body) (hfin : body.foldl phStep ph0 = phFin)
    (hadm : AdmRun alignStep alignAdm aq0 body) (out : List Sym) (k : Key)
    (hpass : alignPass (body ++ [Sym.E]) = (out, k)) :
    (T.data.tableScan T.alignStart ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: out.flatMap encF ∧
      T.data.keyOK T.kid k (T.data.keyOf (Data.tableRun T.data T.alignStart
        ((true, false) :: bitsF (body ++ [Sym.E])))) = true := by
  obtain ⟨hw, hk⟩ := Data.wrapped_pass T.data alignStep alignAdm alignAlphabet T.align_scan
    T.align_end T.align_header (fun _ => rfl) body hb hph hfin hadm
  have hpass' : ((scan alignStep aq0 (body ++ [Sym.E])).1,
      alignKey (scan alignStep aq0 (body ++ [Sym.E])).2) = (out, k) := hpass
  simp only [Prod.mk.injEq] at hpass'
  obtain ⟨hout, hkey⟩ := hpass'
  rw [hout] at hw
  rw [hkey] at hk
  exact ⟨hw, hk⟩

/-- The table run of a word of the PACE alphabet ends on a key (pure). -/
theorem pace_word_table (body : List Sym) (hb : ∀ s ∈ body, s ∈ paceAlphabet)
    (hph : PhRun ph0 body) (hfin : body.foldl phStep ph0 = phFin)
    (hadm : AdmRun paceStep paceAdm pq0 body) (out : List Sym) (k : Key)
    (hpass : pacePass (body ++ [Sym.E]) = (out, k)) :
    (T.data.tableScan T.paceStart ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: out.flatMap encF ∧
      T.data.keyOK T.kid k (T.data.keyOf (Data.tableRun T.data T.paceStart
        ((true, false) :: bitsF (body ++ [Sym.E])))) = true := by
  obtain ⟨hw, hk⟩ := Data.wrapped_pass T.data paceStep paceAdm paceAlphabet T.pace_scan
    T.pace_end T.pace_header (fun _ => rfl) body hb hph hfin hadm
  have hpass' : ((scan paceStep pq0 (body ++ [Sym.E])).1,
      paceKey (scan paceStep pq0 (body ++ [Sym.E])).2) = (out, k) := hpass
  simp only [Prod.mk.injEq] at hpass'
  obtain ⟨hout, hkey⟩ := hpass'
  rw [hout] at hw
  rw [hkey] at hk
  exact ⟨hw, hk⟩

/-- **The table facts of post-SELECT pass `i`** (pure): from `phaseStart j i` on the word of
`stage … i`, the stations write the header bit and `render c (stage … (i+1))`, and the table
run ends on the key id `phaseKid j n i`. -/
theorem phase_table (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ c.n) (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ c.n) :
    (T.data.tableScan (T.phaseStart j i).val ((true, false) :: phaseWord c (p, s) j i)).2 =
        true :: (render c (stage (p, s) j c.n (i + 1))).flatMap encF ∧
      T.data.keyOf (Data.tableRun T.data (T.phaseStart j i).val
        ((true, false) :: phaseWord c (p, s) j i)) = phaseKid T j c.n i := by
  have hstep := BF.stage_step c hwf p hp1 hpn s j hj i hi
  have hkid := kid_passKey T j c.n i hi
  have hph := render_phRun c hc (stage (p, s) j c.n i) (BF.stage_sstar _ j c.n i)
  by_cases hij : i ≤ j
  · have hkey : stageKey j c.n i = Key.ALIGN := stageKey_pass_align hij
    rw [hkey] at hstep
    have hpass : alignPass (render c (stage (p, s) j c.n i)) =
        (render c (stage (p, s) j c.n (i + 1)), passKey j c.n i) := hstep
    simp only [BFTable.phaseStart, hij, if_true]
    show (T.data.tableScan T.alignStart ((true, false) ::
        bitsF (render c (stage (p, s) j c.n i)))).2 = _ ∧
      T.data.keyOf (Data.tableRun T.data T.alignStart
        ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))) = _
    rw [render_eq_rowF c (stage (p, s) j c.n i)] at hpass ⊢
    obtain ⟨hph1, hfin1⟩ := hph
    obtain ⟨hw, hk⟩ := align_word_table T _ (rowF_align c _ (BF.stage_sstar _ j c.n i)
      (BF.stage_bdag_align _ j c.n i hij)) hph1 hfin1 (admRun_rowF_align c _) _ _ hpass
    refine ⟨hw, ?_⟩
    unfold Data.keyOK at hk
    rw [hkid] at hk
    simpa using hk
  · have hkey : stageKey j c.n i = Key.PACE := stageKey_pass_pace (by omega) hi
    rw [hkey] at hstep
    have hpass : pacePass (render c (stage (p, s) j c.n i)) =
        (render c (stage (p, s) j c.n (i + 1)), passKey j c.n i) := hstep
    simp only [BFTable.phaseStart, hij, if_false]
    show (T.data.tableScan T.paceStart ((true, false) ::
        bitsF (render c (stage (p, s) j c.n i)))).2 = _ ∧
      T.data.keyOf (Data.tableRun T.data T.paceStart
        ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))) = _
    rw [render_eq_rowF c (stage (p, s) j c.n i)] at hpass ⊢
    obtain ⟨hph1, hfin1⟩ := hph
    obtain ⟨hw, hk⟩ := pace_word_table T _ (rowF_pace c _ (BF.stage_sstar _ j c.n i)) hph1
      hfin1 (admRun_rowF_pace c _) _ _ hpass
    refine ⟨hw, ?_⟩
    unfold Data.keyOK at hk
    rw [hkid] at hk
    simpa using hk

end BFTableJ

section Rows

open BFTableJ

end Rows

section SeamRetRow

open Tile.Construction.Family.SelectKeyedRoute (Port sourceFaces)

end SeamRetRow

end Tile.Construction.Align.PaceJ


