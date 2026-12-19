-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_support_interpolate_i
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:25:04.123832+00:00
-- url     : https://prove2.me/submissions/6c3c0f4a-8a80-4900-b632-0ea3fd68af95

import Definitions.hex_88.hex_b6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponseSupport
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
import Theorems.hex_b2.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_positiveColumnSupport_convex_mix
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original i=0,v support inequalities cover every i between them. -/
theorem _root_.solution {u x k v L gap Q : ℝ} (hu : 1 < u)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) k) (hQ : 0 < Q) :
    let R := fun i : ℝ => 1 - L + gap + (L - (k - i) * (1 - x)) * x +
      (1 - (L - (k - i) * (1 - x)) * x) * (i / Q)
    positiveColumnSupport u x (k * (1 - x)) ≤ R 0 →
    positiveColumnSupport u x ((k - v) * (1 - x)) ≤ R v →
    ∀ i ∈ Set.Icc (0 : ℝ) v, positiveColumnSupport u x ((k - i) * (1 - x)) ≤ R i := by
  dsimp only
  intro h0 hv' i hi
  let R := fun i : ℝ => 1 - L + gap + (L - (k - i) * (1 - x)) * x +
    (1 - (L - (k - i) * (1 - x)) * x) * (i / Q)
  change positiveColumnSupport u x (k * (1 - x)) ≤ R 0 at h0
  change positiveColumnSupport u x ((k - v) * (1 - x)) ≤ R v at hv'
  change positiveColumnSupport u x ((k - i) * (1 - x)) ≤ R i
  rcases eq_or_lt_of_le hv.1 with he | he
  · have hi0 : i = 0 := by linarith only [hi.1, hi.2, he]
    subst i
    simpa only [sub_zero] using h0
  · let theta := (v - i) / v
    let eta := i / v
    have ht : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hi.2) he.le
    have het : 0 ≤ eta := div_nonneg hi.1 he.le
    have hsum : theta + eta = 1 := by dsimp only [theta, eta]; field_simp [he.ne']; ring
    have hH (j : ℝ) (hj : j ∈ Set.Icc (0 : ℝ) k) : (k - j) * (1 - x) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact mul_nonneg (sub_nonneg.mpr hj.2) (sub_nonneg.mpr hx.2)
      · have hh := mul_le_mul_of_nonneg_left (by linarith only [hx.1] : 1 - x ≤ 1)
          (sub_nonneg.mpr hj.2)
        nlinarith only [hh, hj.1, hk.2]
    have hc := positiveColumnSupport_convex_mix hu hx hx
      (by simpa only [sub_zero] using hH 0 ⟨le_rfl, hk.1⟩) (hH v hv) ht het hsum
    have hxx : theta * x + eta * x = x := by
      calc
        _ = (theta + eta) * x := by ring
        _ = _ := by rw [hsum, one_mul]
    have hHH : theta * (k * (1 - x)) + eta * ((k - v) * (1 - x)) = (k - i) * (1 - x) := by
      dsimp only [theta, eta]
      field_simp [he.ne']
      <;> ring
    rw [hxx, hHH] at hc
    have hcost := add_le_add (mul_le_mul_of_nonneg_left h0 ht) (mul_le_mul_of_nonneg_left hv' het)
    have hgap : R i - (theta * R 0 + eta * R v) = (x * (1 - x) / Q) * i * (v - i) := by
      dsimp only [R, theta, eta]
      field_simp [he.ne', hQ.ne']
      <;> ring
    have hgap0 := mul_nonneg (mul_nonneg (div_nonneg
      (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hQ.le) hi.1) (sub_nonneg.mpr hi.2)
    have hconc : theta * R 0 + eta * R v ≤ R i := by nlinarith only [hgap, hgap0]
    exact hc.trans (hcost.trans hconc)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
