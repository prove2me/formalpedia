-- Prove2me | solution 1 for D1Bound5.PairGraphPrepared4.indexed_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:16:18.855988+00:00
-- url     : https://prove2.me/submissions/53687f90-5160-422d-bf67-659bfef01595

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_41.hex_bf.Def_D1Bound5_SmallPairGraphInputs4_Definitions_001
import Definitions.hex_f2.hex_a5.Def_D1Bound5_SmallPairGraphInputs4_Definitions_002
import Definitions.hex_55.hex_ee.Def_D1Bound5_SmallPairGraphWitnessData4_Definitions_001
import Definitions.hex_19.hex_10.Def_D1Bound5_SmallPairGraphWitnessData4_Definitions_002
import Definitions.hex_04.hex_b8.Def_D1Bound5_SmallPairGraphWitnessData4_Definitions_003

section
namespace D1Bound5.PairGraphPrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    decide (anchorRoot * anchorRoot = smallPairA_4 * smallPairB_4 + 1 ∧
      witnesses.map PairRootWitness.vertex = smallPairClosure_4) = true := by
  have hzip {α β : Type} (xs : List α) (ys : List β)
      (hlen : xs.length ≤ ys.length) :
      List.zipWith (fun x _ => x) xs ys = xs := by
    induction xs generalizing ys with
    | nil => rfl
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        exact congrArg (List.cons x) (ih ys (Nat.le_of_succ_le_succ hlen))
  apply decide_eq_true
  constructor
  · decide +kernel
  · unfold witnesses
    rw [List.map_zipWith]
    change List.zipWith (fun (z : QuadInt 0 1) (_ : QuadInt 0 1 × QuadInt 0 1) => z)
      smallPairClosure_4 rootPairs = smallPairClosure_4
    exact hzip smallPairClosure_4 rootPairs (by decide +kernel)

end D1Bound5.PairGraphPrepared4
end
