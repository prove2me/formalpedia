-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_clipped_joint_weights
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:21:31.121031+00:00
-- url     : https://prove2.me/submissions/69c1b2b3-c181-40c5-a987-23b5ff9beea8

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
import Theorems.hex_fc.hex_f4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_min_cap_add
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem twice_min {v N B : ℝ} :
    2 * min (v / 2) ((N / 2) / B) = min v (N / B) := by
  rcases le_total (v / 2) ((N / 2) / B) with h | h
  · have hh : v ≤ N / B := by
      have hs := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
      convert! hs using 1 <;> ring
    rw [min_eq_left h, min_eq_left hh]
    ring
  · have hh : N / B ≤ v := by
      have hs := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
      convert! hs using 1 <;> ring
    rw [min_eq_right h, min_eq_right hh]
    ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The exact original joint lower bound pays the sum of both capped weights, with its domains. -/
theorem _root_.solution {s U h v N z J J' : ℝ} (hsU : s ≤ U)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hN0 : 0 ≤ N) (hJ : 0 ≤ J) (hJ' : 0 ≤ J')
    (hN : N ≤ 2 * h / (3 : ℝ) ^ (U - 1))
    (hjoint : 2 / ((3 : ℝ) ^ (s - 1) * (1 + 2 * z ^ 2 / 3)) ≤ J + J') :
    let w := min (v / 2) ((N / 2) / (1 + 2 * z ^ 2 / 3))
    0 ≤ w ∧ w ≤ v / 2 ∧ 2 * w ≤ min v (h * J) + min v (h * J') := by
  let B := 1 + 2 * z ^ 2 / 3
  let A := (3 : ℝ) ^ (s - 1)
  let A' := (3 : ℝ) ^ (U - 1)
  let w := min (v / 2) ((N / 2) / B)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hAA : A ≤ A' := Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_right hsU 1)
  have hnum : 0 ≤ 2 * h := mul_nonneg (by norm_num) hh
  have hNatS : N ≤ 2 * h / A := hN.trans (div_le_div_of_nonneg_left hnum hA hAA)
  have hpaid : N / B ≤ h * (J + J') := by
    calc
      _ ≤ (2 * h / A) / B := (div_le_div_iff_of_pos_right hB).mpr hNatS
      _ = h * (2 / (A * B)) := by field_simp [hA.ne', hB.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hjoint hh
  have hmin : min v (N / B) ≤ min v (h * (J + J')) := min_le_min le_rfl hpaid
  have hcaps := oneT_min_cap_add hv (mul_nonneg hh hJ) (mul_nonneg hh hJ')
  rw [← mul_add] at hcaps
  have hw0 : 0 ≤ w := le_min (by positivity) (div_nonneg (by positivity) hB.le)
  refine ⟨hw0, min_le_left _ _, ?_⟩
  change 2 * min (v / 2) ((N / 2) / B) ≤ _
  rw [twice_min]
  exact hmin.trans hcaps
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
