-- Prove2me | solution 1 for ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.indices_lt
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-10-15T06:03:45.856971+00:00
-- url     : https://prove2.me/submissions/276fcf83-a922-493c-82e2-2e65692434e3

import Aesop
import Definitions.hex_a1.hex_6e.Def_APSPSource_RemainingDefinitions
import Definitions.hex_63.hex_d0.Def_APSPSource_ThreeSumApsp_Lang_Regions
import Definitions.hex_c7.hex_e5.Def_APSPSource_ThreeSumApsp_Lang_Syntax
import Definitions.hex_2e.hex_af.Def_APSPSource_ThreeSumApsp_Util_Index
import Definitions.hex_a3.hex_9a.Def_APSPSource_ThreeSumApsp_Util_List
import Definitions.hex_10.hex_a5.Def_ThreeSum1960614_Machine_Bundle003
import Definitions.hex_85.hex_43.Def_ThreeSum1960614_Machine_Bundle004
import Definitions.hex_e7.hex_15.Def_ThreeSum1960614_Machine_Bundle005
import Definitions.hex_47.hex_e7.Def_ThreeSum1960614_Machine_Bundle006
import Definitions.hex_44.hex_54.Def_ThreeSum1960614_Machine_Bundle007
import Definitions.hex_e4.hex_ee.Def_ThreeSum1960614_Machine_Bundle008
import Definitions.hex_f5.hex_92.Def_ThreeSum1960614_Machine_Bundle009
import Definitions.hex_67.hex_0a.Def_ThreeSum1960614_Machine_Bundle010
import Definitions.hex_cc.hex_8f.Def_ThreeSum1960614_Machine_Bundle011
import Definitions.hex_ca.hex_bd.Def_ThreeSum1960614_Machine_Bundle012
import Definitions.hex_9b.hex_c2.Def_ThreeSum1960614_Machine_Bundle013
import Definitions.hex_1c.hex_55.Def_ThreeSum1960614_Machine_Bundle014
import Definitions.hex_8c.hex_86.Def_ThreeSum1960614_Machine_Bundle015
import Definitions.hex_a9.hex_e0.Def_ThreeSum1960614_Machine_Bundle016
import Definitions.hex_12.hex_04.Def_ThreeSum1960614_Machine_Bundle018
import Definitions.hex_1c.hex_fe.Def_ThreeSum1960614_Machine_Bundle020
import Definitions.hex_d9.hex_a2.Def_ThreeSum1962Source_Bundle01
import Definitions.hex_ed.hex_6c.Def_ThreeSum1962Source_Bundle02
import Definitions.hex_53.hex_44.Def_ThreeSum1962Source_Bundle03
import Definitions.hex_e4.hex_ca.Def_ThreeSum1962Source_Bundle04
import Definitions.hex_b5.hex_df.Def_ThreeSum1962Source_Bundle05
import Definitions.hex_6d.hex_5e.Def_ThreeSum1962Source_Bundle06
import Definitions.hex_17.hex_ac.Def_ThreeSum1962Source_Bundle07
import Definitions.hex_f0.hex_32.Def_ThreeSum1962Source_Bundle09
import Lean
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Notation
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pi
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Function.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Finset
end Finset
namespace ThreeSum
end ThreeSum
namespace ThreeSum.BooleanGreedy
end ThreeSum.BooleanGreedy
namespace ThreeSum.Cover
end ThreeSum.Cover
namespace ThreeSum.LightLocalCoverSchedule
end ThreeSum.LightLocalCoverSchedule
namespace ThreeSum.LocalCoverBounds
end ThreeSum.LocalCoverBounds
namespace ThreeSum.LocalHashMoments
end ThreeSum.LocalHashMoments
namespace ThreeSum1960614.Machine.ThreeSum
end ThreeSum1960614.Machine.ThreeSum
namespace ThreeSum1960614.Machine.ThreeSum.BooleanGreedy
end ThreeSum1960614.Machine.ThreeSum.BooleanGreedy
namespace ThreeSum1960614.Machine.ThreeSum.Cover
end ThreeSum1960614.Machine.ThreeSum.Cover
namespace ThreeSum1960614.Machine.ThreeSum.GlobalEncoding
end ThreeSum1960614.Machine.ThreeSum.GlobalEncoding
namespace ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule
end ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule
namespace ThreeSum1960614.Machine.ThreeSum.LocalCoverBounds
end ThreeSum1960614.Machine.ThreeSum.LocalCoverBounds
namespace ThreeSum1960614.Machine.ThreeSum.LocalHashMoments
end ThreeSum1960614.Machine.ThreeSum.LocalHashMoments

namespace ThreeSum1960614.Machine

/-! # An executable finite greedy cover and its logarithmic length bound -/

namespace ThreeSum.Cover
open _root_.ThreeSum.Cover


open _root_.Finset
open scoped _root_.BigOperators

variable {Ω U : Type*} [Inhabited Ω] [DecidableEq U]



theorem selectMap_mem (maps : List Ω) (hne : maps ≠ [])
    (covers : Ω → U → Prop) [DecidableRel covers] (targets : Finset U) :
    _root_.ThreeSum.Cover.selectMap maps covers targets ∈ maps := by
  unfold _root_.ThreeSum.Cover.selectMap
  cases h : maps.argmax (fun ω => (targets.filter (covers ω)).card) with
  | none => exact False.elim (hne (List.argmax_eq_none.mp h))
  | some ω =>
    simp only [Option.getD_some]
    exact List.argmax_mem (f := fun ω => (targets.filter (covers ω)).card)
      (by simpa only [Option.mem_def] using h)























end ThreeSum.Cover

end ThreeSum1960614.Machine

namespace ThreeSum1960614.Machine

/-! # Boolean-array semantics of the already specified finite greedy schedule -/

namespace ThreeSum.BooleanGreedy
open _root_.ThreeSum.BooleanGreedy


open _root_.Finset
open scoped _root_.BigOperators





















theorem choice_lt {matrix : ℕ → ℕ → ℕ} {rows cols : ℕ} (hrows : 0 < rows) (t : ℕ) :
    _root_.ThreeSum.BooleanGreedy.choice matrix rows cols t < rows := by
  apply List.mem_range.mp
  exact _root_.ThreeSum1960614.Machine.ThreeSum.Cover.selectMap_mem _ (by simpa using hrows.ne') _ _







theorem choices_succ (matrix : ℕ → ℕ → ℕ) (rows cols t : ℕ) :
    _root_.ThreeSum.BooleanGreedy.choices matrix rows cols (t+1) = _root_.ThreeSum.BooleanGreedy.choices matrix rows cols t ++ [_root_.ThreeSum.BooleanGreedy.choice matrix rows cols t] := rfl

end ThreeSum.BooleanGreedy

end ThreeSum1960614.Machine

namespace ThreeSum1960614.Machine

/-!
# Exact local schedule occurrence indices

The machine's Boolean matrix uses radix-indexed candidate rows and ordered
residue-pair columns. These changes of representation preserve the entire
original local schedule, including ties and repeated selected maps.
-/

namespace ThreeSum.LightLocalCoverSchedule
open _root_.ThreeSum.LightLocalCoverSchedule


open _root_.Finset
open _root_.ThreeSum.LocalHashMoments
open _root_.ThreeSum1960614.Machine.ThreeSum.LocalHashMoments
open _root_.ThreeSum.LocalCoverBounds
open _root_.ThreeSum1960614.Machine.ThreeSum.LocalCoverBounds
open _root_.ThreeSum1960614.Machine.ThreeSum.GlobalEncoding








theorem rows_pos (h : ℕ) : 0 < _root_.ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.rows h := Nat.pow_pos (_root_.ThreeSum1960614.Machine.ThreeSum.LocalCoverBounds.localPrime_pos h)



























end ThreeSum.LightLocalCoverSchedule

end ThreeSum1960614.Machine

section
open _root_.ThreeSum
open _root_.ThreeSum1960614.Machine.ThreeSum

open _root_.ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule

open _root_.Finset
open _root_.ThreeSum.LocalHashMoments
open _root_.ThreeSum1960614.Machine.ThreeSum.LocalHashMoments
open _root_.ThreeSum.LocalCoverBounds
open _root_.ThreeSum1960614.Machine.ThreeSum.LocalCoverBounds
open _root_.ThreeSum1960614.Machine.ThreeSum.GlobalEncoding
section

theorem ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.indices_lt__implementation_c2ca95a68d (h : ℕ) {i : ℕ} (hi : i ∈ _root_.ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.indices h) : i < _root_.ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.rows h := by
  have hchoices : ∀ t, ∀ j ∈ _root_.ThreeSum.BooleanGreedy.choices (_root_.ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.matrix h) (_root_.ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.rows h) (_root_.ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.cols h) t, j < _root_.ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.rows h := by
    intro t
    induction t with
    | zero => intro j hj; simp [_root_.ThreeSum.BooleanGreedy.choices,_root_.ThreeSum.Cover.greedyChoices] at hj
    | succ t ih =>
      intro j hj
      rw [_root_.ThreeSum1960614.Machine.ThreeSum.BooleanGreedy.choices_succ,List.mem_append,List.mem_singleton] at hj
      rcases hj with hj | rfl
      · exact ih j hj
      · exact _root_.ThreeSum1960614.Machine.ThreeSum.BooleanGreedy.choice_lt (_root_.ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.rows_pos h) t
  exact hchoices _ i hi
end

end

theorem solution : type_of% (@ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.indices_lt__implementation_c2ca95a68d) := (@ThreeSum1960614.Machine.ThreeSum.LightLocalCoverSchedule.indices_lt__implementation_c2ca95a68d)

#print axioms solution
