-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.entropyGradientScore_L2_sq
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:36:39.176414+00:00
-- url     : https://prove2.me/submissions/4868dde5-fb45-4175-98b9-a852ee7cd19c

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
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
import Theorems.hex_ff.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_threeEntropy_bounds
import Theorems.hex_01.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_threeEntropy_logVariance_le
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The weighted second-moment bound retains all zero probability atoms. -/
theorem _root_.solution {p : ℝ} (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4))
    (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) :
    ∑ i, r i * (entropyGradientScore p r i) ^ 2 ≤ (23 / 25 : ℝ) ^ 2 := by
  have hpLo : (27 / 10 : ℝ) ≤ p := hp.1
  have hp0 : 0 < p := by linarith only [hpLo]
  let H := threeEntropy r
  let m := (H - 11 / 20) / p
  obtain ⟨hH0, hH1⟩ := threeEntropy_bounds r hr hs
  have hHabs : |H - 11 / 20| ≤ (11 / 20 : ℝ) := by
    apply abs_le.mpr
    constructor
    · dsimp only [H]
      linarith only [hH0]
    · dsimp only [H]
      linarith only [hH1, Real.log_three_lt_d9]
  have hm : |m| ≤ (11 / 54 : ℝ) := by
    dsimp only [m]
    rw [abs_div, abs_of_pos hp0]
    apply (div_le_iff₀ hp0).mpr
    calc
      _ ≤ (11 / 20 : ℝ) := hHabs
      _ ≤ (11 / 54 : ℝ) * p := by nlinarith only [hpLo]
  have hm2 : m ^ 2 ≤ (11 / 54 : ℝ) ^ 2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hm)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 54) (abs_nonneg m))
    nlinarith only [hmul, sq_abs m]
  have hlog : (∑ i, r i * Real.log (r i)) = -H := by
    simp only [H, threeEntropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
  have hmean : (∑ i, r i * (Real.log (r i) + H)) = 0 := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hlog, hs]
    ring
  have hi (i : Fin 3) : r i * (entropyGradientScore p r i) ^ 2 =
      r i * (Real.log (r i) + H) ^ 2 - 2 * m * (r i * (Real.log (r i) + H)) +
        m ^ 2 * r i := by
    dsimp only [entropyGradientScore, m, H]
    ring
  have hsum : (∑ i, r i * (entropyGradientScore p r i) ^ 2) =
      (∑ i, r i * (Real.log (r i) + H) ^ 2) + m ^ 2 := by
    simp_rw [hi]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hmean, hs]
    ring
  rw [hsum]
  calc
    _ ≤ (4 / 5 : ℝ) + (11 / 54 : ℝ) ^ 2 :=
      add_le_add (threeEntropy_logVariance_le r hr hs) hm2
    _ ≤ (23 / 25 : ℝ) ^ 2 := by norm_num
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
