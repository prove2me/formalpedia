-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.DepositProbeTailBoundary.oldFork_faces
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:25:06.473841+00:00
-- url     : https://prove2.me/submissions/0acfea1a-fef6-4dd7-a38f-7ff2ef5768d9

import Definitions.hex_8d.hex_a1.Def_Tile_Construction_Prefix_ProbeGuide_grp
import Init.Core
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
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
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Defs.LinearOrder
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
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.GetElem
import Init.System.IO
import Init.Util
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Mathlib
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Nat.Bits
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Race.Race55SourcePorts
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem a_distinct (k : Fin 55) : aIn k ≠ aOut k := by
  unfold aIn aOut
  split <;> split <;> simp_all [xm, xp, ym, yp]
  all_goals split <;> simp_all [xm, xp, ym, yp]

theorem s_distinct (k : Fin 92) : sIn k ≠ sOut k := by
  unfold sIn sOut
  split <;> split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]

theorem a_distinct_rev (k : Fin 55) : aOut k ≠ aIn k := Ne.symm (a_distinct k)

theorem s_distinct_rev (k : Fin 92) : sOut k ≠ sIn k := Ne.symm (s_distinct k)

theorem serial_some (di do_ : Direction 3) (li lo g : BaseLabel)
    (d : Direction 3) (h : di ≠ do_) :
    serial di do_ li lo d = some g ↔ (d = di ∧ g = li) ∨ (d = do_ ∧ g = lo) := by
  by_cases hi : d = di
  · subst d; simp [serial, h, eq_comm]
  · simp [serial, hi, eq_comm]

/-- Exact equivalence, including absence of invented exposed ports. The proof
splits geometric bends rather than enumerating route positions. -/
theorem nativeTile_some_iff (r : Role) (d : Direction 3) (g : BaseLabel) :
    nativeTile r d = some g ↔ Port r d g := by
  constructor
  · intro h
    cases r with
    | fork p =>
      simp only [nativeTile] at h
      split at h
      · obtain rfl := Option.some.inj h; subst d; exact .forkGuide p
      · split at h
        · obtain rfl := Option.some.inj h; subst d; exact .forkReset p
        · split at h
          · obtain rfl := Option.some.inj h; subst d; exact .forkLaunch p
          · contradiction
    | apex p k =>
      rcases (serial_some _ _ _ _ _ _ (a_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .apexIn p k
      · exact .apexOut p k
    | start k =>
      rcases (serial_some _ _ _ _ _ _ (s_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .startIn k
      · exact .startOut k
    | claim =>
      rcases (serial_some _ _ _ _ _ _ (by simp [ym,zp])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .claimIn
      · exact .claimOut
    | ain0 =>
      rcases (serial_some _ _ _ _ _ _ (by simp [xp,xm])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .ainIn
      · exact .ainOut
  · intro h
    cases h <;> simp [nativeTile, serial, a_distinct_rev, s_distinct_rev, xm, xp, ym, yp, zp]

end Tile.Construction.Race.Race55Source



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

theorem side_zero (s : String) : Tile.Construction.Labels.SourceSpell.side s 0 = s ++ "#side0" := by
  unfold Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
  rw [show "#side" ++ toString (0 : Fin 4).val = "#side0" from by decide]

/-- The side-zero edit changes a label on yp and preserves its three
source constructor alternatives. -/
theorem sideZeroFork_faces (p : Bool) (e : Direction 3) (g : String)
    (h : Tile.Construction.Prefix.InventoryRepair.sideZeroFork
        (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork p) e = some g) :
    g = Tile.Construction.Race.Race55Source.baseSpell (.guideFork p) ∨
      g = Tile.Construction.Labels.SourceSpell.side (Tile.Construction.Race.Race55Source.baseSpell
          (.resetTerminal p)) 0 ∨
      g = Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p) := by
  by_cases he : e = yp
  · subst e
    apply Or.inr ∘ Or.inl
    rw [side_zero]
    simpa [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork,
      GlueLift.liftTile_apply,Tile.Construction.Race.Race55Source.nativeTile,
          Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,xm,yp,zp] using h.symm
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,if_neg he] at h
    change (Tile.Construction.Race.Race55Source.nativeTile (.fork p) e).map
        Tile.Construction.Race.Race55Source.baseSpell = some g at h
    obtain ⟨b,hb,hg⟩ := Option.map_eq_some_iff.mp h
    have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp hb
    cases hp with
    | forkGuide => exact Or.inl hg.symm
    | forkReset => exact False.elim (he rfl)
    | forkLaunch => exact Or.inr (Or.inr hg.symm)

theorem oldFork_faces_proof (k : Fin 4) (p : Bool) (e : Direction 3) (g : String)
    (h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p e = some g) :
    g = Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Race.Race55Source.baseSpell
        (.guideFork p)) k ∨
      g = Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) 0) k ∨
      g = Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Race.Race55Source.baseSpell
          (.launchNorth p)) k := by
  simp only [Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork,
      Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s,hs,hg⟩ := Option.map_eq_some_iff.mp h
  rcases sideZeroFork_faces p _ s hs with rfl | rfl | rfl
  · exact Or.inl (by simpa only [frozen_eq_frame] using hg.symm)
  · exact Or.inr (Or.inl (by simpa only [frozen_eq_frame] using hg.symm))
  · exact Or.inr (Or.inr (by simpa only [frozen_eq_frame] using hg.symm))

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
theorem solution :
    ∀ (k : Fin 4) (p : Bool) (e : Direction 3) (g : String)
    (h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p e = some g),
    g = Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Race.Race55Source.baseSpell
        (.guideFork p)) k ∨
      g = Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) 0) k ∨
      g = Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Race.Race55Source.baseSpell
          (.launchNorth p)) k :=
  @Tile.Construction.Passes.Delay.DepositProbeTailBoundary.oldFork_faces_proof
end
