-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.mixed_corner_bootstrap
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:56:10.314095+00:00
-- url     : https://prove2.me/submissions/b8bd5f9e-9959-4211-a950-727b2f086f70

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Original corner inequality(1) forces the long length above.92 and angular size below.5. -/
theorem _root_.solution {s a R Q c : ℝ} (hs : 1 < s) (hs2 : s ≤ 2)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (ha : a ∈ Set.Icc (1 - R) 1)
    (hQ : 0 ≤ Q) (hc : c ∈ Set.Icc (0 : ℝ) (283 / 100))
    (hlength : 1 - a ≤ R * Q) (hangular : a * Q ^ (s - 1) ≤ c * R) :
    (23 / 25 : ℝ) < a ∧ Q < 1 / 2 := by
  have ha0 : 0 < a := by linarith only [hR.2, ha.1]
  have hprod := mul_le_mul hc.2 hR.2 hR.1.le (by norm_num : (0 : ℝ) ≤ 283 / 100)
  have hsmall : c * R < a := by nlinarith only [hprod, hR.2, ha.1]
  have he : 0 < s - 1 := sub_pos.mpr hs
  have hQ1 : Q < 1 := by
    by_contra hn
    have hp := Real.rpow_le_rpow zero_le_one (le_of_not_gt hn) he.le
    rw [Real.one_rpow] at hp
    have hm := mul_le_mul_of_nonneg_left hp ha0.le
    nlinarith only [hm, hsmall, hangular]
  have hpower : Q ≤ Q ^ (s - 1) := by
    have hh := Real.rpow_le_rpow_of_exponent_ge' hQ hQ1.le he.le
      (by linarith only [hs2] : s - 1 ≤ 1)
    simpa only [Real.rpow_one] using hh
  have hQa : a * Q ≤ c * R :=
    (mul_le_mul_of_nonneg_left hpower ha0.le).trans hangular
  have hfirst := mul_le_mul_of_nonneg_left hlength ha0.le
  have hsecond := mul_le_mul_of_nonneg_right hQa hR.1.le
  have hreserve : a * (1 - a) ≤ c * R ^ 2 := by nlinarith only [hfirst, hsecond]
  have hR2 := pow_le_pow_left₀ hR.1.le hR.2 2
  have hupper := mul_le_mul hc.2 hR2 (sq_nonneg R) (by norm_num : (0 : ℝ) ≤ 283 / 100)
  have ha92 : (23 / 25 : ℝ) < a := by
    by_contra hn
    have hlo : (2 / 25 : ℝ) ≤ a := by linarith only [ha.1, hR.2]
    have hmul := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_gt hn)) (sub_nonneg.mpr hlo)
    nlinarith only [hmul, hreserve, hupper]
  refine ⟨ha92, ?_⟩
  by_contra hn
  have hhalf := mul_le_mul_of_nonneg_left (le_of_not_gt hn) ha0.le
  nlinarith only [hhalf, hQa, hprod, ha92]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
