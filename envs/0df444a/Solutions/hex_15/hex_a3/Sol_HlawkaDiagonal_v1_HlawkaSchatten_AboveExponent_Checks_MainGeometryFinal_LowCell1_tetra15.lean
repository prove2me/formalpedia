-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1.tetra15
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T01:14:39.495481+00:00
-- url     : https://prove2.me/submissions/77eadfcd-ff84-424f-b715-6c7eed0e2637

import Definitions.hex_bf.hex_8c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell1Final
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ))
    (hq1 : 0 ≤ (93320 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (-319999 / 81445 : ℝ))
    (hq2 : 0 ≤ (190950 / 16289 : ℝ) * a + (-623500 / 16289 : ℝ) * b + (-502500 / 16289 : ℝ) * m + (118541 / 16289 : ℝ))
    (hq3 : 0 ≤ (-20040 / 1253 : ℝ) * a + (48875 / 1253 : ℝ) * b + (36250 / 1253 : ℝ) * m + (-23847 / 6265 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (188575 / 16289 : ℝ) * a + (-625875 / 16289 : ℝ) * b + (-496250 / 16289 : ℝ) * m + (120916 / 16289 : ℝ), (-262895 / 16289 : ℝ) * a + (633000 / 16289 : ℝ) * b + (477500 / 16289 : ℝ) * m + (-298136 / 81445 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (90945 / 16289 : ℝ) * a + (9500 / 16289 : ℝ) * b + (-25000 / 16289 : ℝ) * m + (-308124 / 81445 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
