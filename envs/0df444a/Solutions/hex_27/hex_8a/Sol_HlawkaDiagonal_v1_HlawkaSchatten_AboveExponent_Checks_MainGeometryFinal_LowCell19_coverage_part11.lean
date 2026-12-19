-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part11
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:13:31.443161+00:00
-- url     : https://prove2.me/submissions/1e805c66-58ac-48d4-9df4-7f5a8d031d79

import Definitions.hex_85.hex_fc.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell19Final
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
import Theorems.hex_ff.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra13
import Theorems.hex_52.hex_ce.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_tetra3
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)))
    (hs155 : ¬ (0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)))
    (hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ))
    (hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ))
    (hs393 : ¬ (0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)))
    (hs395 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by first | assumption | linarith
  have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by first | assumption | linarith
  have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by first | assumption | linarith
  have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by first | assumption | linarith
  exact tetra3 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)))
    (hs155 : ¬ (0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)))
    (hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ))
    (hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ))
    (hs393 : ¬ (0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)))
    (hs395 : ¬ (0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)))
    (hs397 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by first | assumption | linarith
  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by first | assumption | linarith
  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by first | assumption | linarith
  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by first | assumption | linarith
  exact tetra13 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)))
    (hs155 : ¬ (0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)))
    (hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ))
    (hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ))
    (hs393 : ¬ (0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)))
    (hs395 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)))
    (hs155 : ¬ (0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)))
    (hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ))
    (hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ))
    (hs393 : ¬ (0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)))
    (hs395 : ¬ (0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)))
    (hs397 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
