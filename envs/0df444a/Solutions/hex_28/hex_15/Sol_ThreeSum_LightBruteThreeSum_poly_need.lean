-- Prove2me | solution 1 for ThreeSum.LightBruteThreeSum.poly_need
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-10-14T14:49:05.307102+00:00
-- url     : https://prove2.me/submissions/3341c0c3-a57c-4276-b0e0-51b17068af6c

import Definitions.hex_a1.hex_6e.Def_APSPSource_RemainingDefinitions
import Definitions.hex_0f.hex_0f.Def_APSPSource_ThreeSumApsp_Lang_Logic
import Definitions.hex_63.hex_d0.Def_APSPSource_ThreeSumApsp_Lang_Regions
import Definitions.hex_63.hex_c3.Def_APSPSource_ThreeSumApsp_Lang_WordSize
import Definitions.hex_d9.hex_a2.Def_ThreeSum1962Source_Bundle01
import Definitions.hex_b5.hex_df.Def_ThreeSum1962Source_Bundle05
import Definitions.hex_17.hex_ac.Def_ThreeSum1962Source_Bundle07
import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Notation
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Light
end Light
namespace ThreeSumApsp.Spec
end ThreeSumApsp.Spec

section


/-!
# A complete original-input solver for the finite exceptional sizes

This four-procedure program checks every original-position triple and all
three inequalities between its indices. Its time is polynomial but is not
the target subquadratic bound. It supplies the exact fallback needed before
the asymptotic parameter regime, with no hypothesis on the integer values
beyond the task's given magnitude bound.
-/

namespace ThreeSum.LightBruteThreeSum

open Light ThreeSumApsp.Spec

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000














variable {lim : Limits} {P : Program}






























theorem poly_need_sourceProof : PolyNeed need := by
  refine ⟨5,3,fun n U => ?_⟩
  let B : ℕ := ((n+1)*(U+1))^3
  have hbaseN : n+1 ≤ (n+1)*(U+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hbaseU : U+1 ≤ (n+1)*(U+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hbase : 1 ≤ (n+1)*(U+1) := Nat.mul_le_mul (by omega : 1 ≤ n+1) (by omega : 1 ≤ U+1)
  have hcube : (n+1)*(U+1) ≤ B := by
    have hh := Nat.le_mul_of_pos_left ((n+1)*(U+1))
      (Nat.one_le_pow 2 _ hbase)
    simpa only [B,pow_succ,pow_zero,one_mul] using hh
  have hN : n ≤ B := (by omega : n ≤ n+1).trans (hbaseN.trans hcube)
  have hU : U ≤ B := (by omega : U ≤ U+1).trans (hbaseU.trans hcube)
  have hN3 : n^3 ≤ B := Nat.pow_le_pow_left (by omega : n ≤ (n+1)*(U+1)) 3
  have h1 : 1 ≤ B := Nat.one_le_pow _ _ hbase
  have hp : polyBound 5 3 [n,U]=32*B := by simp [polyBound,B]
  rw [hp]
  simp only [need,LightOriginalTripleRow.word]
  omega
















end ThreeSum.LightBruteThreeSum

end


theorem solution : Light.PolyNeed ThreeSum.LightBruteThreeSum.need := by
  exact @ThreeSum.LightBruteThreeSum.poly_need_sourceProof

#print axioms solution
