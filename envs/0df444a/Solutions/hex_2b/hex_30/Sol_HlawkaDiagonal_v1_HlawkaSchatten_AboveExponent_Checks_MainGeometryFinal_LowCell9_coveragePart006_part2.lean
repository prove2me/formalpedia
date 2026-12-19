-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart006_part2
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:25:57.518487+00:00
-- url     : https://prove2.me/submissions/12c912ea-1e94-4690-badf-28c3e6f45755

import Definitions.hex_0f.hex_e1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell9DataSplitV1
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
import Theorems.hex_b0.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra10
import Theorems.hex_af.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra11
import Theorems.hex_d1.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra12
import Theorems.hex_52.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra13
import Theorems.hex_8c.hex_97.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra14
import Theorems.hex_d1.hex_2f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra18
import Theorems.hex_bc.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra4
import Theorems.hex_6c.hex_3f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra5
import Theorems.hex_b1.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra6
import Theorems.hex_3c.hex_a9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra7
import Theorems.hex_b5.hex_f4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra8
import Theorems.hex_0d.hex_fc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-8588 / 1991 : ℝ) * a + (2500 / 543 : ℝ) * b + (-950 / 543 : ℝ) * m + (98192 / 29865 : ℝ)))
    (hs249 : ¬ (0 ≤ (113 / 330 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) * m + (-2539 / 1650 : ℝ)))
    (hs633 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ))
    (hs634 : ¬ (0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ)))
    (hs636 : ¬ (0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ)))
    (hs740 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ))
    (hs741 : ¬ (0 ≤ (-5298725 / 3551544 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (1979525 / 3551544 : ℝ)))
    (hs743 : ¬ (0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ)))
    : ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs745 : 0 ≤ (10 / 7 : ℝ) * a + (44140 / 10171 : ℝ) * b + (10 / 7 : ℝ) * m + (-108182 / 50855 : ℝ)
  ·
    have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (44140 / 10171 : ℝ) * b + (10 / 7 : ℝ) * m + (-108182 / 50855 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (26835 / 10171 : ℝ) * b + (15 / 7 : ℝ) * m + (506153 / 203420 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (34025 / 10171 : ℝ) * b + (-25 / 7 : ℝ) * m + (-74801 / 40684 : ℝ) := by first | assumption | linarith
    exact tetra6 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs747 : 0 ≤ (-475 / 461 : ℝ) * a + (3965000 / 669833 : ℝ) * b + (1250 / 461 : ℝ) * m + (-427067 / 669833 : ℝ)
    ·
      have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (3965000 / 669833 : ℝ) * b + (1250 / 461 : ℝ) * m + (-427067 / 669833 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (11250 / 1453 : ℝ) * b + (20125 / 8718 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (-2236250 / 669833 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-12653825 / 4018998 : ℝ) := by first | assumption | linarith
      exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs749 : 0 ≤ (-2500 / 163 : ℝ) * b + (1816250 / 275959 : ℝ) * m + (180325 / 275959 : ℝ)
      ·
        by_cases hs750 : 0 ≤ (5 / 2 : ℝ) * a + (2500 / 163 : ℝ) * b + (-1143875 / 275959 : ℝ) * m + (-903556 / 275959 : ℝ)
        ·
          have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-475 / 124 : ℝ) * a + (-1034025 / 67394 : ℝ) * b + (-6225 / 4348 : ℝ) * m + (764601 / 134788 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5625 / 1087 : ℝ) * b + (-5625 / 1087 : ℝ) * m + (30775 / 4348 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (625 / 62 : ℝ) * a + (1072775 / 67394 : ℝ) * b + (8725 / 4348 : ℝ) * m + (-742319 / 67394 : ℝ) := by first | assumption | linarith
          exact tetra14 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs752 : 0 ≤ (5 / 2 : ℝ) * a + (4125 / 1693 : ℝ) * m + (-4437 / 1693 : ℝ)
          ·
            by_cases hs753 : 0 ≤ (-950 / 543 : ℝ) * a + (2500 / 543 : ℝ) * b + (688750 / 919299 : ℝ) * m + (551684 / 919299 : ℝ)
            ·
              have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4125 / 1693 : ℝ) * m + (-4437 / 1693 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-950 / 543 : ℝ) * a + (2500 / 543 : ℝ) * b + (688750 / 919299 : ℝ) * m + (551684 / 919299 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-815 / 1086 : ℝ) * a + (-2500 / 543 : ℝ) * b + (1143875 / 919299 : ℝ) * m + (903556 / 919299 : ℝ) := by first | assumption | linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs755 : 0 ≤ (-53675 / 17766 : ℝ) * a + (10175 / 8883 : ℝ) * b + (-53675 / 17766 : ℝ) * m + (53675 / 17766 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-53675 / 17766 : ℝ) * a + (10175 / 8883 : ℝ) * b + (-53675 / 17766 : ℝ) * m + (53675 / 17766 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-13925 / 8883 : ℝ) * a + (-13925 / 8883 : ℝ) * b + (46175 / 17766 : ℝ) * m + (8003 / 8883 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-2825 / 5922 : ℝ) * a + (-13750 / 2961 : ℝ) * b + (-13750 / 2961 : ℝ) * m + (12695 / 5922 : ℝ) := by first | assumption | linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs757 : 0 ≤ (-27175 / 5922 : ℝ) * a + (-1250 / 2961 : ℝ) * b + (-1250 / 2961 : ℝ) * m + (23227 / 5922 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-27175 / 5922 : ℝ) * a + (-1250 / 2961 : ℝ) * b + (-1250 / 2961 : ℝ) * m + (23227 / 5922 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-8375 / 2961 : ℝ) * a + (-41425 / 5922 : ℝ) * b + (-8825 / 11844 : ℝ) * m + (10349 / 2961 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (13925 / 5922 : ℝ) * a + (13925 / 5922 : ℝ) * b + (-46175 / 11844 : ℝ) * m + (-8003 / 5922 : ℝ) := by first | assumption | linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs759 : 0 ≤ (-6275 / 846 : ℝ) * a + (-6275 / 846 : ℝ) * b + (-1975 / 1692 : ℝ) * m + (6275 / 846 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-6275 / 846 : ℝ) * a + (-6275 / 846 : ℝ) * b + (-1975 / 1692 : ℝ) * m + (6275 / 846 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-36325 / 5922 : ℝ) * a + (-55175 / 2961 : ℝ) * b + (-36325 / 5922 : ℝ) * m + (54091 / 5922 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (8375 / 987 : ℝ) * a + (41425 / 1974 : ℝ) * b + (8825 / 3948 : ℝ) * m + (-10349 / 987 : ℝ) := by first | assumption | linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs761 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 1087 : ℝ) * b + (625 / 1087 : ℝ) * m + (-23227 / 4348 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-475 / 276 : ℝ) * a + (296525 / 150006 : ℝ) * b + (-1282025 / 300012 : ℝ) * m + (638837 / 300012 : ℝ) := by first | assumption | linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-475 / 124 : ℝ) * a + (-1034025 / 67394 : ℝ) * b + (-6225 / 4348 : ℝ) * m + (764601 / 134788 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5625 / 1087 : ℝ) * b + (-5625 / 1087 : ℝ) * m + (30775 / 4348 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (625 / 62 : ℝ) * a + (1072775 / 67394 : ℝ) * b + (8725 / 4348 : ℝ) * m + (-742319 / 67394 : ℝ) := by first | assumption | linarith
                      exact tetra14 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs764 : 0 ≤ (-53675 / 17766 : ℝ) * a + (10175 / 8883 : ℝ) * b + (-53675 / 17766 : ℝ) * m + (53675 / 17766 : ℝ)
            ·
              have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 1087 : ℝ) * b + (625 / 1087 : ℝ) * m + (-23227 / 4348 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-475 / 276 : ℝ) * a + (296525 / 150006 : ℝ) * b + (-1282025 / 300012 : ℝ) * m + (638837 / 300012 : ℝ) := by first | assumption | linarith
              exact tetra13 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs766 : 0 ≤ (-27175 / 5922 : ℝ) * a + (-1250 / 2961 : ℝ) * b + (-1250 / 2961 : ℝ) * m + (23227 / 5922 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-27175 / 5922 : ℝ) * a + (-1250 / 2961 : ℝ) * b + (-1250 / 2961 : ℝ) * m + (23227 / 5922 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-8375 / 2961 : ℝ) * a + (-41425 / 5922 : ℝ) * b + (-8825 / 11844 : ℝ) * m + (10349 / 2961 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (13925 / 5922 : ℝ) * a + (13925 / 5922 : ℝ) * b + (-46175 / 11844 : ℝ) * m + (-8003 / 5922 : ℝ) := by first | assumption | linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs768 : 0 ≤ (-6275 / 846 : ℝ) * a + (-6275 / 846 : ℝ) * b + (-1975 / 1692 : ℝ) * m + (6275 / 846 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 1087 : ℝ) * b + (625 / 1087 : ℝ) * m + (-23227 / 4348 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-475 / 276 : ℝ) * a + (296525 / 150006 : ℝ) * b + (-1282025 / 300012 : ℝ) * m + (638837 / 300012 : ℝ) := by first | assumption | linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs770 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 1087 : ℝ) * b + (625 / 1087 : ℝ) * m + (-23227 / 4348 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-475 / 276 : ℝ) * a + (296525 / 150006 : ℝ) * b + (-1282025 / 300012 : ℝ) * m + (638837 / 300012 : ℝ) := by first | assumption | linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (-475 / 124 : ℝ) * a + (-1034025 / 67394 : ℝ) * b + (-6225 / 4348 : ℝ) * m + (764601 / 134788 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5625 / 1087 : ℝ) * b + (-5625 / 1087 : ℝ) * m + (30775 / 4348 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (625 / 62 : ℝ) * a + (1072775 / 67394 : ℝ) * b + (8725 / 4348 : ℝ) * m + (-742319 / 67394 : ℝ) := by first | assumption | linarith
                    exact tetra14 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs773 : 0 ≤ (5 / 2 : ℝ) * a + (4125 / 1693 : ℝ) * m + (-4437 / 1693 : ℝ)
        ·
          have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-475 / 124 : ℝ) * a + (-1034025 / 67394 : ℝ) * b + (-6225 / 4348 : ℝ) * m + (764601 / 134788 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5625 / 1087 : ℝ) * b + (-5625 / 1087 : ℝ) * m + (30775 / 4348 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (625 / 62 : ℝ) * a + (1072775 / 67394 : ℝ) * b + (8725 / 4348 : ℝ) * m + (-742319 / 67394 : ℝ) := by first | assumption | linarith
          exact tetra14 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs775 : 0 ≤ (-53675 / 17766 : ℝ) * a + (10175 / 8883 : ℝ) * b + (-53675 / 17766 : ℝ) * m + (53675 / 17766 : ℝ)
          ·
            have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-53675 / 17766 : ℝ) * a + (10175 / 8883 : ℝ) * b + (-53675 / 17766 : ℝ) * m + (53675 / 17766 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-13925 / 8883 : ℝ) * a + (-13925 / 8883 : ℝ) * b + (46175 / 17766 : ℝ) * m + (8003 / 8883 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-2825 / 5922 : ℝ) * a + (-13750 / 2961 : ℝ) * b + (-13750 / 2961 : ℝ) * m + (12695 / 5922 : ℝ) := by first | assumption | linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs777 : 0 ≤ (-27175 / 5922 : ℝ) * a + (-1250 / 2961 : ℝ) * b + (-1250 / 2961 : ℝ) * m + (23227 / 5922 : ℝ)
            ·
              have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-27175 / 5922 : ℝ) * a + (-1250 / 2961 : ℝ) * b + (-1250 / 2961 : ℝ) * m + (23227 / 5922 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-8375 / 2961 : ℝ) * a + (-41425 / 5922 : ℝ) * b + (-8825 / 11844 : ℝ) * m + (10349 / 2961 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (13925 / 5922 : ℝ) * a + (13925 / 5922 : ℝ) * b + (-46175 / 11844 : ℝ) * m + (-8003 / 5922 : ℝ) := by first | assumption | linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs779 : 0 ≤ (-6275 / 846 : ℝ) * a + (-6275 / 846 : ℝ) * b + (-1975 / 1692 : ℝ) * m + (6275 / 846 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-6275 / 846 : ℝ) * a + (-6275 / 846 : ℝ) * b + (-1975 / 1692 : ℝ) * m + (6275 / 846 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-36325 / 5922 : ℝ) * a + (-55175 / 2961 : ℝ) * b + (-36325 / 5922 : ℝ) * m + (54091 / 5922 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (8375 / 987 : ℝ) * a + (41425 / 1974 : ℝ) * b + (8825 / 3948 : ℝ) * m + (-10349 / 987 : ℝ) := by first | assumption | linarith
                exact tetra12 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs781 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 1087 : ℝ) * b + (625 / 1087 : ℝ) * m + (-23227 / 4348 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-475 / 276 : ℝ) * a + (296525 / 150006 : ℝ) * b + (-1282025 / 300012 : ℝ) * m + (638837 / 300012 : ℝ) := by first | assumption | linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 124 : ℝ) * a + (-1034025 / 67394 : ℝ) * b + (-6225 / 4348 : ℝ) * m + (764601 / 134788 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5625 / 1087 : ℝ) * b + (-5625 / 1087 : ℝ) * m + (30775 / 4348 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (625 / 62 : ℝ) * a + (1072775 / 67394 : ℝ) * b + (8725 / 4348 : ℝ) * m + (-742319 / 67394 : ℝ) := by first | assumption | linarith
                  exact tetra14 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-8588 / 1991 : ℝ) * a + (2500 / 543 : ℝ) * b + (-950 / 543 : ℝ) * m + (98192 / 29865 : ℝ)))
    (hs249 : ¬ (0 ≤ (113 / 330 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) * m + (-2539 / 1650 : ℝ)))
    (hs633 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ))
    (hs634 : ¬ (0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ)))
    (hs636 : ¬ (0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ)))
    (hs740 : ¬ (0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ)))
    (hs784 : 0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ))
    : ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs785 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ)
  ·
    have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ) := by first | assumption | linarith
    exact tetra5 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs787 : 0 ≤ (10 / 7 : ℝ) * a + (44140 / 10171 : ℝ) * b + (10 / 7 : ℝ) * m + (-108182 / 50855 : ℝ)
    ·
      have hq0 : 0 ≤ (-95000 / 62069 : ℝ) * a + (-95000 / 62069 : ℝ) * b + (250000 / 62069 : ℝ) * m + (95000 / 62069 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (12908125 / 6641383 : ℝ) * a + (51701250 / 6641383 : ℝ) * b + (4824375 / 6641383 : ℝ) * m + (-19115025 / 6641383 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (109319575 / 26565532 : ℝ) * a + (-52971875 / 6641383 : ℝ) * b + (-1480625 / 6641383 : ℝ) * m + (-57926443 / 26565532 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-1124225 / 248276 : ℝ) * a + (106875 / 62069 : ℝ) * b + (-281250 / 62069 : ℝ) * m + (1124225 / 248276 : ℝ) := by first | assumption | linarith
      exact tetra18 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs789 : 0 ≤ (-475 / 461 : ℝ) * a + (3965000 / 669833 : ℝ) * b + (1250 / 461 : ℝ) * m + (-427067 / 669833 : ℝ)
      ·
        have hq0 : 0 ≤ (-15000 / 1453 : ℝ) * b + (3600 / 1453 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (3965000 / 669833 : ℝ) * b + (1250 / 461 : ℝ) * m + (-427067 / 669833 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (11250 / 1453 : ℝ) * b + (20125 / 8718 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (-2236250 / 669833 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-12653825 / 4018998 : ℝ) := by first | assumption | linarith
        exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs791 : 0 ≤ (-2500 / 163 : ℝ) * b + (1816250 / 275959 : ℝ) * m + (180325 / 275959 : ℝ)
        ·
          have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-2500 / 163 : ℝ) * b + (1816250 / 275959 : ℝ) * m + (180325 / 275959 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (5 / 2 : ℝ) * a + (2500 / 163 : ℝ) * b + (-1143875 / 275959 : ℝ) * m + (-903556 / 275959 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-5 / 2 : ℝ) * a + (3375 / 1693 : ℝ) * m + (2680 / 1693 : ℝ) := by first | assumption | linarith
          exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs793 : 0 ≤ (5 / 2 : ℝ) * a + (4125 / 1693 : ℝ) * m + (-4437 / 1693 : ℝ)
          ·
            have hq0 : 0 ≤ (-7500 / 1693 : ℝ) * m + (3450 / 1693 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4125 / 1693 : ℝ) * m + (-4437 / 1693 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-950 / 543 : ℝ) * a + (2500 / 543 : ℝ) * b + (688750 / 919299 : ℝ) * m + (551684 / 919299 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-815 / 1086 : ℝ) * a + (-2500 / 543 : ℝ) * b + (1143875 / 919299 : ℝ) * m + (903556 / 919299 : ℝ) := by first | assumption | linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs795 : 0 ≤ (-53675 / 17766 : ℝ) * a + (10175 / 8883 : ℝ) * b + (-53675 / 17766 : ℝ) * m + (53675 / 17766 : ℝ)
            ·
              by_cases hs796 : 0 ≤ (-13925 / 8883 : ℝ) * a + (-13925 / 8883 : ℝ) * b + (46175 / 17766 : ℝ) * m + (8003 / 8883 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-53675 / 17766 : ℝ) * a + (10175 / 8883 : ℝ) * b + (-53675 / 17766 : ℝ) * m + (53675 / 17766 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-13925 / 8883 : ℝ) * a + (-13925 / 8883 : ℝ) * b + (46175 / 17766 : ℝ) * m + (8003 / 8883 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-2825 / 5922 : ℝ) * a + (-13750 / 2961 : ℝ) * b + (-13750 / 2961 : ℝ) * m + (12695 / 5922 : ℝ) := by first | assumption | linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs798 : 0 ≤ (-27175 / 5922 : ℝ) * a + (-1250 / 2961 : ℝ) * b + (-1250 / 2961 : ℝ) * m + (23227 / 5922 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-27175 / 5922 : ℝ) * a + (-1250 / 2961 : ℝ) * b + (-1250 / 2961 : ℝ) * m + (23227 / 5922 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-8375 / 2961 : ℝ) * a + (-41425 / 5922 : ℝ) * b + (-8825 / 11844 : ℝ) * m + (10349 / 2961 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (13925 / 5922 : ℝ) * a + (13925 / 5922 : ℝ) * b + (-46175 / 11844 : ℝ) * m + (-8003 / 5922 : ℝ) := by first | assumption | linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs800 : 0 ≤ (-6275 / 846 : ℝ) * a + (-6275 / 846 : ℝ) * b + (-1975 / 1692 : ℝ) * m + (6275 / 846 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 1087 : ℝ) * b + (625 / 1087 : ℝ) * m + (-23227 / 4348 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-475 / 276 : ℝ) * a + (296525 / 150006 : ℝ) * b + (-1282025 / 300012 : ℝ) * m + (638837 / 300012 : ℝ) := by first | assumption | linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs802 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 1087 : ℝ) * b + (625 / 1087 : ℝ) * m + (-23227 / 4348 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-475 / 276 : ℝ) * a + (296525 / 150006 : ℝ) * b + (-1282025 / 300012 : ℝ) * m + (638837 / 300012 : ℝ) := by first | assumption | linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs804 : 0 ≤ (-475 / 124 : ℝ) * a + (-1034025 / 67394 : ℝ) * b + (-6225 / 4348 : ℝ) * m + (764601 / 134788 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (-475 / 124 : ℝ) * a + (-1034025 / 67394 : ℝ) * b + (-6225 / 4348 : ℝ) * m + (764601 / 134788 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5625 / 1087 : ℝ) * b + (-5625 / 1087 : ℝ) * m + (30775 / 4348 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (625 / 62 : ℝ) * a + (1072775 / 67394 : ℝ) * b + (8725 / 4348 : ℝ) * m + (-742319 / 67394 : ℝ) := by first | assumption | linarith
                        exact tetra14 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-95000 / 62069 : ℝ) * a + (-95000 / 62069 : ℝ) * b + (250000 / 62069 : ℝ) * m + (95000 / 62069 : ℝ) := by first | assumption | linarith
                        have hq1 : 0 ≤ (12908125 / 6641383 : ℝ) * a + (51701250 / 6641383 : ℝ) * b + (4824375 / 6641383 : ℝ) * m + (-19115025 / 6641383 : ℝ) := by first | assumption | linarith
                        have hq2 : 0 ≤ (109319575 / 26565532 : ℝ) * a + (-52971875 / 6641383 : ℝ) * b + (-1480625 / 6641383 : ℝ) * m + (-57926443 / 26565532 : ℝ) := by first | assumption | linarith
                        have hq3 : 0 ≤ (-1124225 / 248276 : ℝ) * a + (106875 / 62069 : ℝ) * b + (-281250 / 62069 : ℝ) * m + (1124225 / 248276 : ℝ) := by first | assumption | linarith
                        exact tetra18 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs807 : 0 ≤ (-27175 / 5922 : ℝ) * a + (-1250 / 2961 : ℝ) * b + (-1250 / 2961 : ℝ) * m + (23227 / 5922 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-27175 / 5922 : ℝ) * a + (-1250 / 2961 : ℝ) * b + (-1250 / 2961 : ℝ) * m + (23227 / 5922 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-8375 / 2961 : ℝ) * a + (-41425 / 5922 : ℝ) * b + (-8825 / 11844 : ℝ) * m + (10349 / 2961 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (13925 / 5922 : ℝ) * a + (13925 / 5922 : ℝ) * b + (-46175 / 11844 : ℝ) * m + (-8003 / 5922 : ℝ) := by first | assumption | linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs809 : 0 ≤ (-6275 / 846 : ℝ) * a + (-6275 / 846 : ℝ) * b + (-1975 / 1692 : ℝ) * m + (6275 / 846 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 987 : ℝ) * a + (5000 / 987 : ℝ) * b + (5000 / 987 : ℝ) * m + (-5000 / 987 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-6275 / 846 : ℝ) * a + (-6275 / 846 : ℝ) * b + (-1975 / 1692 : ℝ) * m + (6275 / 846 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-36325 / 5922 : ℝ) * a + (-55175 / 2961 : ℝ) * b + (-36325 / 5922 : ℝ) * m + (54091 / 5922 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (8375 / 987 : ℝ) * a + (41425 / 1974 : ℝ) * b + (8825 / 3948 : ℝ) * m + (-10349 / 987 : ℝ) := by first | assumption | linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs811 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (625 / 1087 : ℝ) * b + (625 / 1087 : ℝ) * m + (-23227 / 4348 : ℝ) := by first | assumption | linarith
                    have hq2 : 0 ≤ (-625 / 138 : ℝ) * a + (-1072775 / 150006 : ℝ) * b + (-270475 / 300012 : ℝ) * m + (742319 / 150006 : ℝ) := by first | assumption | linarith
                    have hq3 : 0 ≤ (-475 / 276 : ℝ) * a + (296525 / 150006 : ℝ) * b + (-1282025 / 300012 : ℝ) * m + (638837 / 300012 : ℝ) := by first | assumption | linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs813 : 0 ≤ (-475 / 124 : ℝ) * a + (-1034025 / 67394 : ℝ) * b + (-6225 / 4348 : ℝ) * m + (764601 / 134788 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 1087 : ℝ) * b + (5000 / 1087 : ℝ) * m + (-800 / 1087 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (-475 / 124 : ℝ) * a + (-1034025 / 67394 : ℝ) * b + (-6225 / 4348 : ℝ) * m + (764601 / 134788 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5625 / 1087 : ℝ) * b + (-5625 / 1087 : ℝ) * m + (30775 / 4348 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (625 / 62 : ℝ) * a + (1072775 / 67394 : ℝ) * b + (8725 / 4348 : ℝ) * m + (-742319 / 67394 : ℝ) := by first | assumption | linarith
                      exact tetra14 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-95000 / 62069 : ℝ) * a + (-95000 / 62069 : ℝ) * b + (250000 / 62069 : ℝ) * m + (95000 / 62069 : ℝ) := by first | assumption | linarith
                      have hq1 : 0 ≤ (12908125 / 6641383 : ℝ) * a + (51701250 / 6641383 : ℝ) * b + (4824375 / 6641383 : ℝ) * m + (-19115025 / 6641383 : ℝ) := by first | assumption | linarith
                      have hq2 : 0 ≤ (109319575 / 26565532 : ℝ) * a + (-52971875 / 6641383 : ℝ) * b + (-1480625 / 6641383 : ℝ) * m + (-57926443 / 26565532 : ℝ) := by first | assumption | linarith
                      have hq3 : 0 ≤ (-1124225 / 248276 : ℝ) * a + (106875 / 62069 : ℝ) * b + (-281250 / 62069 : ℝ) * m + (1124225 / 248276 : ℝ) := by first | assumption | linarith
                      exact tetra18 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-8588 / 1991 : ℝ) * a + (2500 / 543 : ℝ) * b + (-950 / 543 : ℝ) * m + (98192 / 29865 : ℝ)))
    (hs249 : ¬ (0 ≤ (113 / 330 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) * m + (-2539 / 1650 : ℝ)))
    (hs633 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ))
    (hs634 : ¬ (0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ)))
    (hs636 : ¬ (0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ)))
    (hs740 : 0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ))
    (hs741 : ¬ (0 ≤ (-5298725 / 3551544 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (1979525 / 3551544 : ℝ)))
    (hs743 : ¬ (0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ))),
∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-8588 / 1991 : ℝ) * a + (2500 / 543 : ℝ) * b + (-950 / 543 : ℝ) * m + (98192 / 29865 : ℝ)))
    (hs249 : ¬ (0 ≤ (113 / 330 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) * m + (-2539 / 1650 : ℝ)))
    (hs633 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ))
    (hs634 : ¬ (0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ)))
    (hs636 : ¬ (0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ)))
    (hs740 : ¬ (0 ≤ (44969 / 16596 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-44969 / 16596 : ℝ)))
    (hs784 : 0 ≤ (5 / 2 : ℝ) * a + (8250 / 1453 : ℝ) * b + (-8319 / 2906 : ℝ)),
∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
