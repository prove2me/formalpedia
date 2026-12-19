-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.mixed_corner_unit_row_deficit
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:15:46.23808+00:00
-- url     : https://prove2.me/submissions/74229247-17d5-46fa-b404-84cb10e0eca5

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

/-- The two original unit rows and their common T-head factor pay the mixed remainder E/(1-E). -/
theorem _root_.solution {Y L X Z z h d1 d2 d3 E : ℝ}
    (hY : Y ∈ Set.Icc (0 : ℝ) 1) (hL : L ∈ Set.Icc (0 : ℝ) 1)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hhz : h ≤ z)
    (hd3 : d3 ∈ Set.Icc (0 : ℝ) 1)
    (hE : h ≤ E) (hE1 : E < 1)
    (hd1 : d1 ≤ 1 - h * d3) (hd2 : d2 ≤ 1 - h * d3)
    (hrow1 : Y * d1 + X * d2 + z * d3 = 1)
    (hrow2 : L * d1 + Z * d2 + h * d3 = 1)
    (hbudget : X + Z + z - h ≤ E) :
    2 - Y - L ≤ E / (1 - E) := by
  let F := 1 - h * d3
  have hhd3 := mul_le_mul_of_nonneg_left hd3.2 hh
  have hFmin : 1 - E ≤ F := by dsimp only [F]; nlinarith only [hhd3, hE]
  have hF : 0 < F := (sub_pos.mpr hE1).trans_le hFmin
  have hF1 : F ≤ 1 := by dsimp only [F]; nlinarith only [mul_nonneg hh hd3.1]
  have hsum1 : 1 ≤ (Y + X) * F + z * d3 := by
    have h1 := mul_le_mul_of_nonneg_left hd1 hY.1
    have h2 := mul_le_mul_of_nonneg_left hd2 hX
    dsimp only [F]
    nlinarith only [h1, h2, hrow1]
  have hsum2 : F ≤ (L + Z) * F := by
    have h1 := mul_le_mul_of_nonneg_left hd1 hL.1
    have h2 := mul_le_mul_of_nonneg_left hd2 hZ
    dsimp only [F]
    nlinarith only [h1, h2, hrow2]
  have hLZ : 1 ≤ L + Z := by
    apply (mul_le_mul_iff_left₀ hF).mp
    convert! hsum2 using 1 <;> ring
  have hfirst : F * (1 - Y - X) ≤ (z - h) * d3 := by
    dsimp only [F] at hsum1 ⊢
    nlinarith only [hsum1]
  have hsecond : F * (1 - L) ≤ F * Z :=
    mul_le_mul_of_nonneg_left (by linarith only [hLZ] : 1 - L ≤ Z) hF.le
  have hsmall := mul_le_mul_of_nonneg_left hF1 (add_nonneg hX hZ)
  have hlast := mul_le_mul_of_nonneg_left hd3.2 (sub_nonneg.mpr hhz)
  have htotal : F * (2 - Y - L) ≤ E := by
    nlinarith only [hfirst, hsecond, hsmall, hlast, hbudget]
  have hmissing : 0 ≤ 2 - Y - L := by linarith only [hY.2, hL.2]
  have hchange := mul_le_mul_of_nonneg_right hFmin hmissing
  apply (le_div_iff₀ (sub_pos.mpr hE1)).mpr
  nlinarith only [hchange, htotal]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
