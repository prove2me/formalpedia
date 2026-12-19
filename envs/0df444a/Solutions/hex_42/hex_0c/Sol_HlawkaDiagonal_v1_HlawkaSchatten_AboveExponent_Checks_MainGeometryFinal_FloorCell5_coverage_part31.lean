-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5.coverage_part31
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:45:45.833235+00:00
-- url     : https://prove2.me/submissions/4879e0af-dbec-46d4-a22e-56bc8d35496c

import Definitions.hex_4d.hex_28.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell5Final
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ))
    (hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ))
    (hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (20585 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-17585 / 4464 : ℝ), (-4775 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (10703 / 4464 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (125 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-149 / 24 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ))
    (hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ))
    (hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (115 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-67 / 24 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-8215 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (2287 / 5928 : ℝ), (1320 / 247 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-1320 / 247 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ))
    (hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(3675 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (3768 / 4061 : ℝ), (-25 / 4 : ℝ) * a + (-13500 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (95885 / 16244 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 4 : ℝ) * a + (-100 / 31 : ℝ) * b + (-555 / 124 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ))
    (hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ))
    (hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-100 / 31 : ℝ) * b + (871 / 124 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (3275 / 372 : ℝ) * a + (19100 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-101261 / 11532 : ℝ), (-475 / 186 : ℝ) * a + (-26075 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (23707 / 5766 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ))
    (hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (34875 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-2965 / 9367 : ℝ), (-25 / 4 : ℝ) * a + (-10650 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (199523 / 37468 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (25 / 4 : ℝ) * a + (100 / 29 : ℝ) * b + (-801 / 116 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ))
    (hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ))
    (hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 4 : ℝ) * a + (100 / 29 : ℝ) * b + (533 / 116 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (425 / 52 : ℝ) * a + (-3600 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-172163 / 28652 : ℝ), (-25 / 13 : ℝ) * a + (22125 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-3457 / 7163 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ))
    (hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-10 : ℝ) * b + (6625 / 859 : ℝ) * m + (16057 / 8590 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4750 / 859 : ℝ) * m + (61011 / 17180 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (25 / 4 : ℝ) * a + (2500 / 859 : ℝ) * m + (-21839 / 3436 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ))
    (hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-25 / 4 : ℝ) * a + (2500 / 859 : ℝ) * m + (17675 / 3436 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (3500 / 859 : ℝ) * m + (-51511 / 17180 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (10 : ℝ) * b + (-1625 / 859 : ℝ) * m + (-26467 / 8590 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra12 (a b m : ℝ)
    (hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ))
    (hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (-38575 / 5313 : ℝ) * b + (625 / 5313 : ℝ) * m + (19 / 7 : ℝ), (-25 / 4 : ℝ) * a + (25450 / 5313 : ℝ) * b + (12500 / 5313 : ℝ) * m + (99 / 28 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (25 / 4 : ℝ) * a + (-2500 / 759 : ℝ) * b + (2500 / 759 : ℝ) * m + (-21 / 4 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra13 (a b m : ℝ)
    (hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (-25 / 4 : ℝ) * a + (-2500 / 759 : ℝ) * b + (2500 / 759 : ℝ) * m + (25 / 4 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (25 / 4 : ℝ) * a + (-16700 / 5313 : ℝ) * b + (-21250 / 5313 : ℝ) * m + (-99 / 28 : ℝ), (325 / 483 : ℝ) * b + (3125 / 483 : ℝ) * m + (-12 / 7 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra14 (a b m : ℝ)
    (hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ))
    (hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ))
    (hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ))
    (hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-34475 / 6732 : ℝ) * a + (1900 / 1683 : ℝ) * b + (-5000 / 1683 : ℝ) * m + (34475 / 6732 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (10925 / 10098 : ℝ) * a + (-15575 / 5049 : ℝ) * b + (-14375 / 5049 : ℝ) * m + (9271 / 10098 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (121475 / 20196 : ℝ) * a + (19850 / 5049 : ℝ) * b + (3125 / 5049 : ℝ) * m + (-141671 / 20196 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

set_option maxHeartbeats 0 in
private theorem tetra15 (a b m : ℝ)
    (hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ))
    (hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ))
    (hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ))
    (hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-132875 / 20196 : ℝ) * a + (-22700 / 5049 : ℝ) * b + (4375 / 5049 : ℝ) * m + (153071 / 20196 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (11875 / 10098 : ℝ) * a + (26975 / 5049 : ℝ) * b + (-15625 / 5049 : ℝ) * m + (-21973 / 10098 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (49675 / 6732 : ℝ) * a + (1900 / 1683 : ℝ) * b + (-5000 / 1683 : ℝ) * m + (-42943 / 6732 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-12 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (15939 / 1250 : ℝ)))
    (hs217 : ¬ (0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ)))
    (hs437 : ¬ (0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)))
    (hs579 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ))
    (hs580 : ¬ (0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs608 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
  ·
    by_cases hs609 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
    ·
      have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
      have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
      have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
      have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
      exact tetra4 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs611 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
      ·
        by_cases hs612 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
          have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
          have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs614 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
          ·
            have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
            have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs616 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
            ·
              have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
              have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs618 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
              ·
                have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
        have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
        have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
        have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
        exact tetra14 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs622 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
    ·
      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
      have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
      have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
      exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs624 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
      ·
        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
        have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
        exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs626 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
        ·
          have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
          have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
          have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs628 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
          ·
            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
            have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs630 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
            ·
              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs632 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ)
              ·
                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs634 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                ·
                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs636 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                  ·
                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs638 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ)
                    ·
                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs640 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                        have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                        have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                        exact tetra14 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                        have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                        have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                        exact tetra15 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
