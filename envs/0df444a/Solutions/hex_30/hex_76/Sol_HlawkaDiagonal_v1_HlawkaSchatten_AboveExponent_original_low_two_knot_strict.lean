-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.original_low_two_knot_strict
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:59:09.229757+00:00
-- url     : https://prove2.me/submissions/c8f2487c-8997-4485-ae6f-181fef699b78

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
import Theorems.hex_58.hex_37.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_low_trial_target_chord
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Strict endpoint bounds survive a closed convex combination, including a zero weight. -/
private theorem original_strict_weighted_bounds {a b x y X Y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : x < X) (hy : y < Y) :
    a * x + b * y < a * X + b * Y := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith only [hab, ha0]
    simpa only [ha0, hb1, zero_mul, one_mul, zero_add] using hy
  · have ha1 : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha1)
      (mul_le_mul_of_nonneg_left hy.le hb)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original two closed-knot tests pay the entire low reciprocal-exponent target. -/
theorem _root_.solution {F : ℝ → ℝ} {t S B : ℝ}
    (hF : ConvexOn ℝ (Set.Ici (1 / 2 : ℝ)) F)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) (10 / 17 : ℝ)) (hS : 1 ≤ S)
    (hlo : F (10 / 17 : ℝ) <
      (2 - (20057 / 20000 : ℝ) - 9 / 2500) * S + 20057 / 20000 + 9 / 2500 + B)
    (hhi : F (1 / 2 : ℝ) <
      (2 - (18347 / 20000 : ℝ) - 9 / 2500) * S + 18347 / 20000 + 9 / 2500 + B) :
    F t < (2 - ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t)) * S +
      ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t) + B := by
  let a : ℝ := (34 / 3 : ℝ) * (t - 1 / 2)
  let b : ℝ := 1 - a
  have ha : 0 ≤ a := by dsimp only [a]; nlinarith only [ht.1]
  have hb : 0 ≤ b := by dsimp only [b, a]; nlinarith only [ht.2]
  have hab : a + b = 1 := by dsimp only [b]; ring
  have hrep : t = a * (10 / 17 : ℝ) + b * (1 / 2 : ℝ) := by dsimp only [a, b]; ring
  have hconv := hF.2 (show (10 / 17 : ℝ) ∈ Set.Ici (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Ici (1 / 2 : ℝ) by norm_num) ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [← hrep] at hconv
  have hstrict := original_strict_weighted_bounds ha hb hab hlo hhi
  have hpaid := low_trial_target_chord (by linarith only [ht.1] : 0 < t) hab hrep hS (B := B)
  exact hconv.trans_lt (hstrict.trans_le hpaid)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
