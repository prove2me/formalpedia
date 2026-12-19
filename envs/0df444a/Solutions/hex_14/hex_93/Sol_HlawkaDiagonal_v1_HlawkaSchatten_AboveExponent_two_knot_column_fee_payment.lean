-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_column_fee_payment
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:41:06.206898+00:00
-- url     : https://prove2.me/submissions/5b021e37-2de4-445a-bf0a-7554e767b9b7

import Definitions.hex_32.hex_25.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TwoKnotColumnPayment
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
import Theorems.hex_07.hex_71.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_complement_power_lower
import Theorems.hex_66.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_positive_power_with_fee
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Both true expressions for the SAME pair pay the whole original varying-g column. -/
private theorem two_knot_linear_column_lower {a b g0 g1 x n0 n1 n2 t0 t1 P : ℝ}
    (Y : Fin 4 → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hg : g0 ≤ g1)
    (hx : 0 ≤ x) (hcap0 : g0*x ≤ 1) (hcap1 : g1*x ≤ 1)
    (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2)
    (hY : ∀ j,0 ≤ Y j) (hY2 : Y 2 ≤ 1) (hY3 : Y 3 ≤ 1)
    (ht0 : 0 < t0) (ht : t0 ≤ t1)
    (hp0 : Y 0^(a*t0+b*t1)+n0*Y 1^(a*t0+b*t1)=P)
    (hp1 : n1*Y 2^(a*t0+b*t1)+n2*Y 3^(a*t0+b*t1)=P) :
    (1-x*((g0-g1)^2/(8*min g0 g1)))*P ≤
      a*dddLinearColumn g0 x n0 n1 n2 Y t0+b*dddLinearColumn g1 x n0 n1 n2 Y t1 := by
  let G := a*g0+b*g1
  let K := (g0-g1)^2/(8*min g0 g1)
  have h0 := two_knot_positive_power_with_fee ha hb hab hg0 hg1 (hY 0) ht0 (ht0.trans_le ht)
  have h1 := two_knot_positive_power_with_fee ha hb hab hg0 hg1 (hY 1) ht0 (ht0.trans_le ht)
  change (G-K)*Y 0^(a*t0+b*t1) ≤ _ at h0
  change (G-K)*Y 1^(a*t0+b*t1) ≤ _ at h1
  have hc : 1-g1*x ≤ 1-g0*x := by
    have h := mul_le_mul_of_nonneg_right hg hx
    linarith only [h]
  have h2 := two_knot_complement_power_lower ha hb hab (sub_nonneg.mpr hcap0)
    (sub_nonneg.mpr hcap1) hc (hY 2) hY2 ht0 ht
  have h3 := two_knot_complement_power_lower ha hb hab (sub_nonneg.mpr hcap0)
    (sub_nonneg.mpr hcap1) hc (hY 3) hY3 ht0 ht
  have hcmean : a*(1-g0*x)+b*(1-g1*x)=1-G*x := by
    dsimp only [G]
    rw [show b=1-a by linarith only [hab]]
    ring
  rw [hcmean] at h2 h3
  have h := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h0 hx)
      (mul_le_mul_of_nonneg_left h1 (mul_nonneg hn0 hx)))
    (add_le_add (mul_le_mul_of_nonneg_left h2 hn1) (mul_le_mul_of_nonneg_left h3 hn2))
  have he : x*((G-K)*Y 0^(a*t0+b*t1))+n0*x*((G-K)*Y 1^(a*t0+b*t1)) +
      (n1*((1-G*x)*Y 2^(a*t0+b*t1))+n2*((1-G*x)*Y 3^(a*t0+b*t1))) = (1-x*K)*P := by
    calc
      _ = x*(G-K)*(Y 0^(a*t0+b*t1)+n0*Y 1^(a*t0+b*t1))+
          (1-G*x)*(n1*Y 2^(a*t0+b*t1)+n2*Y 3^(a*t0+b*t1)) := by ring
      _ = _ := by rw [hp0,hp1];ring
  rw [he] at h
  change (1-x*K)*P ≤ _
  convert h using 1 <;> (try dsimp only [dddLinearColumn]) <;> (first | rfl | ring)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original triangle bound pays exactly the same fee, with no replacement norm. -/
theorem _root_.solution {a b g0 g1 x n0 n1 n2 t0 t1 P N : ℝ}
    (Y : Fin 4 → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hg : g0 ≤ g1)
    (hx : 0 ≤ x) (hcap0 : g0*x ≤ 1) (hcap1 : g1*x ≤ 1)
    (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2)
    (hY : ∀ j,0 ≤ Y j) (hY2 : Y 2 ≤ 1) (hY3 : Y 3 ≤ 1)
    (ht0 : 0 < t0) (ht : t0 ≤ t1)
    (hp0 : Y 0^(a*t0+b*t1)+n0*Y 1^(a*t0+b*t1)=P)
    (hp1 : n1*Y 2^(a*t0+b*t1)+n2*Y 3^(a*t0+b*t1)=P) (hPN : P ≤ N) :
    P ≤ a*dddLinearColumn g0 x n0 n1 n2 Y t0+b*dddLinearColumn g1 x n0 n1 n2 Y t1+
      x*((g0-g1)^2/(8*min g0 g1))*N := by
  have h := two_knot_linear_column_lower Y ha hb hab hg0 hg1 hg hx hcap0 hcap1
    hn0 hn1 hn2 hY hY2 hY3 ht0 ht hp0 hp1
  have hK : 0 ≤ x*((g0-g1)^2/(8*min g0 g1)) :=
    mul_nonneg hx (div_nonneg (sq_nonneg _) (by positivity))
  have hN := mul_le_mul_of_nonneg_left hPN hK
  nlinarith only [h,hN]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
