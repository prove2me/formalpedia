-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1.coverage_part1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:22:56.652115+00:00
-- url     : https://prove2.me/submissions/f350105b-6dff-4df9-a304-f808a9113f70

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
import Theorems.hex_0d.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra0
import Theorems.hex_2c.hex_31.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra1
import Theorems.hex_15.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra15
import Theorems.hex_fa.hex_de.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra2
import Theorems.hex_f7.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra3
import Theorems.hex_71.hex_51.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra4
import Theorems.hex_9f.hex_63.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra5
import Theorems.hex_80.hex_2a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra6
import Theorems.hex_cc.hex_da.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra7
import Theorems.hex_6e.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra8
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ))
    (hs2 : 0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (-2686 / 125 : ℝ) * a + (-10 : ℝ) * m + (57351 / 3125 : ℝ)
  ·
    have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-2686 / 125 : ℝ) * a + (-10 : ℝ) * m + (57351 / 3125 : ℝ) := by first | assumption | linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs5 : 0 ≤ (-5443 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (477727 / 135000 : ℝ)
    ·
      have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
      exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs7 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ)
      ·
        by_cases hs8 : 0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (87088 / 1131 : ℝ) * a + (57500 / 1131 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-1910908 / 28275 : ℝ) := by first | assumption | linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs10 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ)
          ·
            by_cases hs11 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ)
            ·
              by_cases hs12 : 0 ≤ (2686 / 375 : ℝ) * a + (-10 / 3 : ℝ) * m + (-42031 / 9375 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (2686 / 375 : ℝ) * a + (-10 / 3 : ℝ) * m + (-42031 / 9375 : ℝ) := by first | assumption | linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs14 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ)
                ·
                  have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs16 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ)
                  ·
                    by_cases hs17 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ) := by first | assumption | linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs19 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs24 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ)
            ·
              have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs26 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ)
              ·
                by_cases hs27 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ) := by first | assumption | linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs29 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs32 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs35 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ)
        ·
          have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs37 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (5221 / 1700 : ℝ) * a + (375 / 136 : ℝ) * b + (-475 / 136 : ℝ) * m + (-85891 / 42500 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs39 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ)
            ·
              by_cases hs40 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs42 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (625 / 201 : ℝ) * b + (6067 / 2010 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (-35375 / 189141 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-7101977 / 1891410 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs45 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ)
              ·
                have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (625 / 201 : ℝ) * b + (6067 / 2010 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (-35375 / 189141 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-7101977 / 1891410 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ))
    (hs2 : ¬ (0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ)))
    (hs48 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs49 : 0 ≤ (-5443 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (477727 / 135000 : ℝ)
  ·
    have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-5443 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (477727 / 135000 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-5123 / 1350 : ℝ) * a + (125 / 216 : ℝ) * b + (-475 / 216 : ℝ) * m + (434747 / 135000 : ℝ) := by first | assumption | linarith
    exact tetra1 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs51 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ)
    ·
      by_cases hs52 : 0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ)
      ·
        have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (87088 / 1131 : ℝ) * a + (57500 / 1131 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-1910908 / 28275 : ℝ) := by first | assumption | linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
        exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs55 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ)
      ·
        have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (2686 / 375 : ℝ) * a + (-10 / 3 : ℝ) * m + (-42031 / 9375 : ℝ) := by first | assumption | linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs57 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ)
        ·
          by_cases hs58 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (5221 / 1700 : ℝ) * a + (375 / 136 : ℝ) * b + (-475 / 136 : ℝ) * m + (-85891 / 42500 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs60 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ)
            ·
              have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (625 / 201 : ℝ) * b + (6067 / 2010 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (-35375 / 189141 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-7101977 / 1891410 : ℝ) := by first | assumption | linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs62 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ)
              ·
                have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (625 / 201 : ℝ) * b + (6067 / 2010 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (-35375 / 189141 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-7101977 / 1891410 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs65 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs67 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ)
            ·
              by_cases hs68 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ)
              ·
                have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs70 : 0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (625 / 201 : ℝ) * b + (6067 / 2010 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (-35375 / 189141 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-7101977 / 1891410 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (93320 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (-319999 / 81445 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (190950 / 16289 : ℝ) * a + (-623500 / 16289 : ℝ) * b + (-502500 / 16289 : ℝ) * m + (118541 / 16289 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-20040 / 1253 : ℝ) * a + (48875 / 1253 : ℝ) * b + (36250 / 1253 : ℝ) * m + (-23847 / 6265 : ℝ) := by first | assumption | linarith
                  exact tetra15 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (93320 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (-319999 / 81445 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (190950 / 16289 : ℝ) * a + (-623500 / 16289 : ℝ) * b + (-502500 / 16289 : ℝ) * m + (118541 / 16289 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-20040 / 1253 : ℝ) * a + (48875 / 1253 : ℝ) * b + (36250 / 1253 : ℝ) * m + (-23847 / 6265 : ℝ) := by first | assumption | linarith
              exact tetra15 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ))
    (hs2 : 0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ))
    (hs2 : ¬ (0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ)))
    (hs48 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
