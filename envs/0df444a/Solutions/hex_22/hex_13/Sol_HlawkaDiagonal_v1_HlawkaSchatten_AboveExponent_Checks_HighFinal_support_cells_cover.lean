-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.support_cells_cover
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:21:34.190335+00:00
-- url     : https://prove2.me/submissions/169184b3-c735-4c93-a080-5234a02e2503

import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

private theorem adjacent_bracket (tail : List ℚ) (a b : ℚ) (x : ℝ)
    (hlast : (a :: tail).getLast? = some b) (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) (hab : a ≠ b) :
    ∃ lo hi : ℚ, (lo, hi) ∈ (a :: tail).zip tail ∧ (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) := by
  induction tail generalizing a with
  | nil =>
    have he : a = b := by simpa only [List.getLast?_singleton, Option.some.injEq] using hlast
    exact (hab he).elim
  | cons c tail ih =>
    by_cases hxc : x ≤ (c : ℝ)
    · refine ⟨a, c, ?_, ha, hxc⟩
      exact List.mem_cons_self
    · have hcx : (c : ℝ) < x := lt_of_not_ge hxc
      have hcb : c ≠ b := by intro he; subst c; exact (not_lt_of_ge hb) hcx
      have hlast' : (c :: tail).getLast? = some b := by simpa using hlast
      rcases ih c hlast' hcx.le hcb with ⟨lo, hi, hm, hlo, hhi⟩
      refine ⟨lo, hi, ?_, hlo, hhi⟩
      exact List.mem_cons_of_mem _ hm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

/-- The unchanged original point lists cover every real point of the whole closed unit interval. -/
theorem _root_.solution (side : Bool) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ab ∈ supportCells side, (ab.1 : ℝ) ≤ x ∧ x ≤ (ab.2 : ℝ) := by
  cases side
  · simpa only [Prod.exists, supportCells, supportPoints, Bool.false_eq_true, ↓reduceIte, List.tail_cons] using
      adjacent_bracket [3/10, 1/2, 31/50, 69/100, 37/50, 39/50, 41/50, 43/50, 91/100, 24/25, 1]
        0 1 x rfl (by simpa only [Rat.cast_zero] using hx.1)
        (by simpa only [Rat.cast_one] using hx.2) (by norm_num)
  · simpa only [Prod.exists, supportCells, supportPoints, ↓reduceIte, List.tail_cons] using
      adjacent_bracket [1/10, 3/10, 1/2, 13/20, 4/5, 1] 0 1 x rfl (by simpa only [Rat.cast_zero] using hx.1)
        (by simpa only [Rat.cast_one] using hx.2) (by norm_num)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
