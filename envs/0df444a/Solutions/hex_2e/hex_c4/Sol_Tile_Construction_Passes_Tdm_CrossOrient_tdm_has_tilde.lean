-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:58:23.740526+00:00
-- url     : https://prove2.me/submissions/6d3f2086-bb83-4d43-b60a-c709280220d6

import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellFaithful (macro-body dependencies)
section

namespace Tile.Construction.Passes.Lift.SpellFaithful

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful

end

-- source: Tile.Construction.Probe.SpellFaithful3 (macro-body dependencies)
section

namespace Tile.Construction.Probe.SpellFaithful3

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl

theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl

theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

end Tile.Construction.Probe.SpellFaithful3

end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



end

-- source: Tile.Construction.Passes.Tdm.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.SpellInj

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdm.StationRef (spellM spellBaseM)

open Tile.Construction.Family.FOrientCore (Functional)

theorem phi_digits (n : ℕ) : (Nat.toDigits 10 n).map phi = Nat.toDigits 10 n := by
  have h : ∀ c ∈ Nat.toDigits 10 n, phi c = c := by
    intro c hc
    have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c hc
    unfold phi
    split_ifs with hm
    · subst hm; exact absurd hd (by decide)
    · rfl
  exact (List.map_congr_left h).trans (List.map_id' _)

theorem phi_bit (v : Bool) :
    (if v = true then "1" else "0").toList.map phi = (if v = true then "1" else "0").toList := by
  cases v <;> decide

theorem phi_store (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList.map phi =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList := by
  cases e <;> decide

theorem phi_inout (o : Bool) :
    (if o = true then "out" else "in").toList.map phi =
        (if o = true then "out" else "in").toList := by
  cases o <;> decide

theorem pass_lt (x : Pass) : x.val < 11 := by omega

theorem phi_lo (jm : Pass) (μ : Mode) (p b : Bool) (nxt : Bool) (n : ℕ) :
    (spellM jm μ p b (.lo nxt n)).toList.map phi =
      (spellN (castP jm) p b (.lo nxt n)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_ln (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.ln e)).toList.map phi =
      (spellN (castP jm) p b (.ln e)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_bi (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.bi)).toList.map phi =
      (spellN (castP jm) p b (.bi)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_cp (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.cp)).toList.map phi =
      (spellN (castP jm) p b (.cp)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_branch (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.branch v)).toList.map phi =
      (spellN (castP jm) p b (.branch v)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_q (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.q v)).toList.map phi =
      (spellN (castP jm) p b (.q v)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_d (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.d v)).toList.map phi =
      (spellN (castP jm) p b (.d v)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_sa (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.sa v)).toList.map phi =
      (spellN (castP jm) p b (.sa v)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_store' (jm : Pass) (μ : Mode) (p b : Bool)
    (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (spellM jm μ p b (.store e)).toList.map phi =
      (spellN (castP jm) p b (.store e)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_northPath (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.northPath k)).toList.map phi =
      (spellN (castP jm) p b (.northPath k)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_evenJog (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.evenJog e)).toList.map phi =
      (spellN (castP jm) p b (.evenJog e)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_evenDrop (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.evenDrop e)).toList.map phi =
      (spellN (castP jm) p b (.evenDrop e)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_oddRepair (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.oddRepair k)).toList.map phi =
      (spellN (castP jm) p b (.oddRepair k)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_returnPath (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.returnPath k)).toList.map phi =
      (spellN (castP jm) p b (.returnPath k)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_bridge (jm : Pass) (μ : Mode) (p b : Bool) (k : Fin 2) (o : Bool) :
    (spellM jm μ p b (.bridge k o)).toList.map phi =
      (spellN (castP jm) p b (.bridge k o)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_guideIn (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.guide .entrance)).toList.map phi =
      (spellN (castP jm) p b (.guide .entrance)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_guideEdge (jm : Pass) (μ : Mode) (p b : Bool) (i : Fin 62) :
    (spellM jm μ p b (.guide (.edge i))).toList.map phi =
      (spellN (castP jm) p b (.guide (.edge i))).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_guideFork (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.guide .fork)).toList.map phi =
      (spellN (castP jm) p b (.guide .fork)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_reset (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.reset)).toList.map phi =
      (spellN (castP jm) p b (.reset)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_spellM (jm : Pass) (μ : Mode) (p b : Bool) (l : LL) (hl : NS l) :
    (spellM jm μ p b l).toList.map phi =
      (spellN (castP jm) p b l).toList ++ (modeStr μ).toList := by
  cases l with
  | shear l k => exact hl.elim
  | missing => exact hl.elim
  | lo nxt n => exact phi_lo jm μ p b nxt n
  | ln e => exact phi_ln jm μ p b e
  | bi => exact phi_bi jm μ p b
  | cp => exact phi_cp jm μ p b
  | branch v => exact phi_branch jm μ p b v
  | q v => exact phi_q jm μ p b v
  | d v => exact phi_d jm μ p b v
  | sa v => exact phi_sa jm μ p b v
  | store e => exact phi_store' jm μ p b e
  | northPath k => exact phi_northPath jm μ p b k
  | evenJog e => exact phi_evenJog jm μ p b e
  | evenDrop e => exact phi_evenDrop jm μ p b e
  | oddRepair k => exact phi_oddRepair jm μ p b k
  | returnPath k => exact phi_returnPath jm μ p b k
  | bridge k o => exact phi_bridge jm μ p b k o
  | guide g =>
    cases g with
    | entrance => exact phi_guideIn jm μ p b
    | edge i => exact phi_guideEdge jm μ p b i
    | fork => exact phi_guideFork jm μ p b
  | reset => exact phi_reset jm μ p b

end Tile.Construction.Passes.Tdm.SpellInj



end

-- source: Tile.Construction.Passes.Tdm.LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN)

open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS phi_spellM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN shearN_form)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem ns_of_canon (γ : GLab) (hγ : CanonN γ = true) (hs : NSN γ = true) :
    ∃ j p b l, NS l ∧ (γ = .rdr j p l ∨ γ = .prv j p b l) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · refine ⟨j, p, false, l, ?_, Or.inl rfl⟩
    cases l <;> first | trivial | exact absurd hγ (Bool.eq_false_iff.mp rfl)
  · refine ⟨j, p, b, l, ?_, Or.inr rfl⟩
    cases l <;> first | trivial | exact absurd hγ (Bool.eq_false_iff.mp rfl) |
      exact absurd hs (Bool.eq_false_iff.mp rfl)

theorem phi_spellGM (jm : Pass) (μ : Mode) (γ : GLab) (hγ : CanonN γ = true) (hs : NSN γ = true) :
    (spellGM jm μ γ).toList.map phi =
      (spellG (setP (castP jm) γ)).toList ++ (modeStr μ).toList := by
  obtain ⟨j, p, b, l, hl, rfl | rfl⟩ := ns_of_canon γ hγ hs
  · exact phi_spellM jm μ p false l hl
  · exact phi_spellM jm μ p b l hl

theorem shearM_toList (jm : Pass) (μ : Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p b : Bool) (l : LL) (k : ℕ) :
    (spellGM jm μ (.prv j p b (.shear l k))).toList =
      "c43-r1-shear[tdm,".toList ++ ((spellGM jm μ (.prv j p b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellGM, spellM, Tile.Construction.Family.F0Tdm.shearSpelling]
  simp

end Tile.Construction.Passes.Tdm.LabelDir



end

-- source: Tile.Construction.Passes.Tdm.RouteDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr phi_digits pass_lt)

open Tile.Construction.Passes.Tdn.RouteOrient (inLab_shallow)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Family.FOrientCore (Functional)

theorem phi_resetStart (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .resetStart).toList.map phi =
      (spellT (castP j) p .resetStart).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_tailEdge (j : Pass) (μ : Mode) (p : Bool) (i : ℕ) :
    (spellTM j μ p (.tailEdge i)).toList.map phi =
      (spellT (castP j) p (.tailEdge i)).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_tailFork (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .tailFork).toList.map phi =
      (spellT (castP j) p .tailFork).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_lowerStart (j : Pass) (μ : Mode) (p f : Bool) :
    (spellTM j μ p (.lowerStart f)).toList.map phi =
      (spellT (castP j) p (.lowerStart f)).toList ++
        (modeStr μ).toList := by
  cases f <;> ((
                  (
                      dsimp only [
                        spellTM, spellT, modeStr,
                        Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                        Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                        Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                        Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
                        Tile.Construction.Passes.Tdm.Core.modeSpell,
                        Tile.Construction.Passes.Tdm.Core.parityName,
                        Tile.Construction.Passes.Tdn.Core.resetStart,
                        Tile.Construction.Passes.Tdn.Core.keyName,
                        Tile.Construction.Passes.Tdn.Core.parityName,
                        Tile.Construction.Passes.Tdn.Route.tailEdge,
                        Tile.Construction.Passes.Tdn.Route.tailFork,
                        Tile.Construction.Passes.Tdn.Route.lowerStart,
                        Tile.Construction.Passes.Tdn.Route.lowerEdge,
                        Tile.Construction.Passes.Tdn.Route.westIn,
                        Tile.Construction.Passes.Tdn.Route.westEdge,
                        Tile.Construction.Passes.Tdn.Route.westArrive,
                        Tile.Construction.Passes.Tdn.Route.upperStart,
                        Tile.Construction.Passes.Tdn.Route.headEdge,
                        Tile.Construction.Passes.Tdn.Route.routeLabel,
                        Tile.Construction.Passes.Tdn.Route.keyed,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                        castP]
                      cases p <;> cases μ <;>
                        simp [phi, phi_digits, pass_lt])))

theorem phi_lowerEdge (j : Pass) (μ : Mode) (p f : Bool) (i : ℕ) :
    (spellTM j μ p (.lowerEdge f i)).toList.map phi =
      (spellT (castP j) p (.lowerEdge f i)).toList ++
        (modeStr μ).toList := by
  cases f <;> ((
                  (
                      dsimp only [
                        spellTM, spellT, modeStr,
                        Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                        Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                        Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                        Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
                        Tile.Construction.Passes.Tdm.Core.modeSpell,
                        Tile.Construction.Passes.Tdm.Core.parityName,
                        Tile.Construction.Passes.Tdn.Core.resetStart,
                        Tile.Construction.Passes.Tdn.Core.keyName,
                        Tile.Construction.Passes.Tdn.Core.parityName,
                        Tile.Construction.Passes.Tdn.Route.tailEdge,
                        Tile.Construction.Passes.Tdn.Route.tailFork,
                        Tile.Construction.Passes.Tdn.Route.lowerStart,
                        Tile.Construction.Passes.Tdn.Route.lowerEdge,
                        Tile.Construction.Passes.Tdn.Route.westIn,
                        Tile.Construction.Passes.Tdn.Route.westEdge,
                        Tile.Construction.Passes.Tdn.Route.westArrive,
                        Tile.Construction.Passes.Tdn.Route.upperStart,
                        Tile.Construction.Passes.Tdn.Route.headEdge,
                        Tile.Construction.Passes.Tdn.Route.routeLabel,
                        Tile.Construction.Passes.Tdn.Route.keyed,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                        castP]
                      cases p <;> cases μ <;>
                        simp [phi, phi_digits, pass_lt])))

theorem phi_westIn (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .westIn).toList.map phi =
      (spellT (castP j) p .westIn).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_westEdge (j : Pass) (μ : Mode) (p : Bool) (i : ℕ) :
    (spellTM j μ p (.westEdge i)).toList.map phi =
      (spellT (castP j) p (.westEdge i)).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_westArrive (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .westArrive).toList.map phi =
      (spellT (castP j) p .westArrive).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_upperStart (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .upperStart).toList.map phi =
      (spellT (castP j) p .upperStart).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_headEdge (j : Pass) (μ : Mode) (p : Bool) (i : ℕ) :
    (spellTM j μ p (.headEdge i)).toList.map phi =
      (spellT (castP j) p (.headEdge i)).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

/-- Only the first two TDM gates launch another TDM pass. -/
theorem phi_launch (j : Pass) (μ : Mode) (p : Bool)
    (hj : j.val < 2) :
    (spellTM j μ p .launch).toList.map phi =
      (spellT (castP j) p .launch).toList ++
        (modeStr μ).toList := by
  have hN : (castP j).val < 11 := pass_lt j
  dsimp only [
    spellTM, spellT,
    Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch,
    Tile.Construction.Passes.Tdn.Core.nextLaunch]
  simp only [hj, hN, dite_true]
  exact Tile.Construction.Passes.Tdm.SpellInj.phi_lo
    (⟨j.val + 1, by omega⟩ : Pass) μ (!p) false false 3

/-- The guard excludes the exceptional launch only from this helper. -/
theorem phi_spellTM (j : Pass) (μ : Mode) (p : Bool) (l : LR)
    (hl : NotShear l) (hj : l = .launch → j.val < 2) :
    (spellTM j μ p l).toList.map phi =
      (spellT (castP j) p l).toList ++ (modeStr μ).toList := by
  cases l with
  | resetStart => exact phi_resetStart j μ p
  | tailEdge i => exact phi_tailEdge j μ p i
  | tailFork => exact phi_tailFork j μ p
  | lowerStart f => exact phi_lowerStart j μ p f
  | lowerEdge f i => exact phi_lowerEdge j μ p f i
  | westIn => exact phi_westIn j μ p
  | westEdge i => exact phi_westEdge j μ p i
  | westArrive => exact phi_westArrive j μ p
  | upperStart => exact phi_upperStart j μ p
  | headEdge i => exact phi_headEdge j μ p i
  | launch => exact phi_launch j μ p (hj rfl)
  | shear l k => exact hl.elim
  | missing => exact hl.elim

end Tile.Construction.Passes.Tdm.RouteDir



end

-- source: Tile.Construction.Passes.Tdm.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp shearN_form)

open Tile.Construction.Passes.Tdm.StationRef (spellM)

open Tile.Construction.Passes.Tdm.SpellInj (phi phi_digits castP modeStr)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP phi_spellGM shearM_toList RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.RouteDir (phi_spellTM)

open Tile.Construction.Passes.Tdn.RouteOrient (inLab_shallow)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem final_launch (j : Pass) (μ : Mode) (p : Bool) (hj : ¬ j.val < 2) :
    spellTM j μ p .launch = delayBase p ++ modeStr μ := by
  change Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p = _
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
  rw [dif_neg hj]
  cases μ <;>
    simp [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Tdm.RouteFamily.delayMode,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell, modeStr, delayBase,
          String.append_assoc]

end Tile.Construction.Passes.Tdm.ComponentOrient



end

-- source: Tile.Construction.Passes.Tdm.CrossOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab)

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

theorem tilde_of_phi_suffix {s : String} {base : List Char}
    (mu : Tile.Construction.Passes.Tdm.Core.Mode)
    (h : s.toList.map phi = base ++ (modeStr mu).toList) : '~' ∈ s.toList := by
  have hm : '~' ∈ s.toList.map phi := by
    rw [h]
    apply List.mem_append_right
    cases mu <;> simp [modeStr]
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
  have hc' : c = '~' := by
    unfold phi at he
    split_ifs at he with hM
    · exact False.elim ((by decide : ('N' : Char) ≠ '~') he)
    · exact he
  exact hc' ▸ hc

theorem tdm_station_tilde (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Tile.Construction.Passes.Tdm.Core.Mode)
    (gamma : GLab) (hg : CanonN gamma = true) : '~' ∈ (spellGM j mu gamma).toList := by
  cases hs : NSN gamma
  · obtain ⟨jN,p,b,l,n,rfl⟩ := Tile.Construction.Probe.SpellFaithful3.shearN_form hs
    have hbase : CanonN (.prv jN p b l) = true ∧ NSN (.prv jN p b l) = true := by
      cases l <;> simp_all [CanonN, NSN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase]
    rw [Tile.Construction.Passes.Tdm.LabelDir.shearM_toList]
    exact List.mem_append_right _ (List.mem_append_left _
      (tilde_of_phi_suffix mu (Tile.Construction.Passes.Tdm.LabelDir.phi_spellGM j mu _ hbase.1
          hbase.2)))
  · exact tilde_of_phi_suffix mu (Tile.Construction.Passes.Tdm.LabelDir.phi_spellGM j mu gamma hg
      hs)

theorem tdm_route_base_tilde (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Tile.Construction.Passes.Tdm.Core.Mode) (p : Bool) (l : LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    '~' ∈ (spellTM j mu p l).toList := by
  by_cases he : l = .launch
  · subst l
    by_cases hj : j.val < 2
    · exact tilde_of_phi_suffix mu (Tile.Construction.Passes.Tdm.RouteDir.phi_launch j mu p hj)
    · rw [Tile.Construction.Passes.Tdm.ComponentOrient.final_launch j mu p hj, String.toList_append]
      apply List.mem_append_right
      cases mu <;> simp [modeStr]
  · exact tilde_of_phi_suffix mu
      (Tile.Construction.Passes.Tdm.RouteDir.phi_spellTM j mu p l hl (fun h => (he h).elim))

theorem tdm_route_tilde (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Tile.Construction.Passes.Tdm.Core.Mode) (p : Bool) (l : LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    '~' ∈ (spellTM j mu p l).toList := by
  cases l
  case shear a n =>
    dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
    simp only [String.toList_append, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (tdm_route_base_tilde j mu p a hl))))
  case missing => exact hl.elim
  all_goals exact tdm_route_base_tilde j mu p _ trivial

/-- Every original TDM receiving label carries an actual mode token. The
outer shear contains the original crossed mode-suffixed label. -/
theorem tdm_has_tilde_proof {L : String} {d : Direction 3} (h : RecvTdm L d) :
    '~' ∈ L.toList := by
  rcases h with ⟨j,mu,gamma,hg,rfl,rfl⟩ | ⟨j,mu,p,en,hen,rfl,rfl⟩
  · exact tdm_station_tilde j mu gamma hg
  · exact tdm_route_tilde j mu p _ (Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen)

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

end Tile.Construction.Passes.Tdm.CrossOrient



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.CrossOrient in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.StructJ (GLab) in
open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy) in
open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm) in
open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn) in
open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM) in
open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR) in
open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN) in
theorem solution :
    ∀ {L : String} {d : Direction 3} (h : RecvTdm L d),
    '~' ∈ L.toList :=
  @Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde_proof
end
