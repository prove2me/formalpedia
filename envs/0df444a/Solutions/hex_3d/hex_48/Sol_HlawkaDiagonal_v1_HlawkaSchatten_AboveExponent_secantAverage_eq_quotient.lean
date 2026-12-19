-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.secantAverage_eq_quotient
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:13:49.232655+00:00
-- url     : https://prove2.me/submissions/3d73e6a2-1e24-4c3d-a9cc-342aac745cc6

import Definitions.hex_8e.hex_5e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_Secant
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
open MeasureTheory
/-- Differentiability through every signed scalar, with no nonzero-coordinate premise. -/
private theorem hasDerivAt_secantMean {p : ℝ} (hp : 2 < p) (v : ℝ) :
    HasDerivAt (secantMean p) (secantMeanSlope p v) v := by
  have hp0 : 0 < p := by linarith
  have hb : 0 < (1 + |v| ^ p) / 2 := by positivity
  have hi := ((hasDerivAt_abs_rpow v (by linarith : 1 < p)).const_add 1).div_const 2
  have hd := hi.rpow_const (p := 1 / p) (Or.inl hb.ne')
  convert hd using 1
  · rfl
  · unfold secantMeanSlope
    field_simp [hp0.ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open MeasureTheory
private theorem continuous_secantMeanSlope_comp {α : Type*} [TopologicalSpace α]
    (p v : α → ℝ) (hc : Continuous p) (hv : Continuous v) (hp : ∀ a, 2 < p a) :
    Continuous (fun a => secantMeanSlope (p a) (v a)) := by
  have hi : Continuous (fun a => |v a| ^ p a) :=
    hv.abs.rpow hc (fun a => Or.inr (by linarith [hp a]))
  have hb : Continuous (fun a => (1 + |v a| ^ p a) / 2) :=
    (continuous_const.add hi).div_const 2
  have hr : Continuous (fun a => 1 / p a - 1) :=
    (continuous_const.div hc (fun a => by linarith [hp a])).sub continuous_const
  have ho := hb.rpow hr (fun _ => Or.inl (by positivity))
  have hs : Continuous (fun a => |v a| ^ (p a - 2)) :=
    hv.abs.rpow (hc.sub continuous_const) (fun a => Or.inr (by linarith [hp a]))
  exact ((continuous_const.mul ho).mul hs).mul hv
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open MeasureTheory
/-- Away from the endpoint the average is exactly the ordinary normalized quotient. -/
theorem _root_.solution {p v : ℝ} (hp : 2 < p) (hv : 0 ≤ v) (hv1 : v ≠ 1) :
    secantAverage p v = 2 * (1 - ((1 + v ^ p) / 2) ^ (1 / p)) / (1 - v) := by
  have hD : Continuous (secantMeanSlope p) :=
    continuous_secantMeanSlope_comp (fun _ : ℝ => p) id continuous_const continuous_id
      (fun _ => hp)
  have hpath : Continuous (fun t : ℝ => 1 + t * (v - 1)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have ht := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (f := secantMean p) (f' := secantMeanSlope p) (z₀ := (1 : ℝ)) (z₁ := v - 1)
    (by simpa only [smul_eq_mul, Function.comp_def] using (hD.comp hpath).continuousOn)
    (fun t _ => hasDerivAt_secantMean hp (1 + t • (v - 1)))
  have htv : (v - 1) *
      (∫ t in (0 : ℝ)..1, secantMeanSlope p (1 + t * (v - 1))) =
      ((1 + v ^ p) / 2) ^ (1 / p) - 1 := by
    simpa [secantMean, smul_eq_mul, show (1 : ℝ) + (v - 1) = v by ring,
      abs_of_nonneg hv] using ht
  unfold secantAverage
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hv1))).mpr
  nlinarith [htv]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
