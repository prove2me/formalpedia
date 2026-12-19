-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.quadratic_upper_of_slope_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:21:21.739429+00:00
-- url     : https://prove2.me/submissions/75005afe-d508-4ca3-8bca-9cc2bda85227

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

/-- A second derivative bounded by K gives the original quadratic upper estimate. -/
theorem _root_.solution {f g h : ℝ → ℝ} {K y : ℝ} (hy : 0 ≤ y)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) y, h x ≤ K) :
    f y ≤ f 0 + g 0 * y + (K / 2) * y ^ 2 := by
  let G := fun x : ℝ => g x - K * x
  have hG (x : ℝ) : HasDerivAt G (h x - K) x := by
    have hh := (hg x).sub ((hasDerivAt_id x).const_mul K)
    convert! hh using 1 <;> (try dsimp only [G]) <;> (try simp only [id_eq]) <;> ring
  have hGdiff : Differentiable ℝ G := fun x => (hG x).differentiableAt
  have hantiG : AntitoneOn G (Set.Icc 0 y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 y) hGdiff.continuous.continuousOn
      hGdiff.differentiableOn
    intro x hx
    rw [(hG x).deriv]
    exact sub_nonpos.mpr (hbound x (interior_subset hx))
  have hslope (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) y) : g x - g 0 - K * x ≤ 0 := by
    have hh := hantiG ⟨le_rfl, hy⟩ hx hx.1
    dsimp only [G] at hh
    nlinarith only [hh]
  let F := fun x : ℝ => f x - g 0 * x - (K / 2) * x ^ 2
  have hF (x : ℝ) : HasDerivAt F (g x - g 0 - K * x) x := by
    have hlinear := (hasDerivAt_id x).const_mul (g 0)
    have hquadratic := ((hasDerivAt_id x).pow 2).const_mul (K / 2)
    have hh := ((hf x).sub hlinear).sub hquadratic
    convert! hh using 1 <;> (try dsimp only [F]) <;> (try simp only [id_eq]) <;> ring
  have hFdiff : Differentiable ℝ F := fun x => (hF x).differentiableAt
  have hantiF : AntitoneOn F (Set.Icc 0 y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 y) hFdiff.continuous.continuousOn
      hFdiff.differentiableOn
    intro x hx
    rw [(hF x).deriv]
    exact hslope x (interior_subset hx)
  have hfinal := hantiF ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  dsimp only [F] at hfinal
  nlinarith only [hfinal]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
