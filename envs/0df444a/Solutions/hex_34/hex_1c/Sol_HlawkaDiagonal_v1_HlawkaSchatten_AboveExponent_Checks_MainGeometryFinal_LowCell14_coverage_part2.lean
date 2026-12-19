-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part2
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:58:31.102303+00:00
-- url     : https://prove2.me/submissions/59f7a48f-00c6-4ea0-8314-e68d595cb8a9

import Definitions.hex_d2.hex_e5.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell14Final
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
import Theorems.hex_ab.hex_05.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra2
import Theorems.hex_07.hex_89.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra3
import Theorems.hex_10.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra4
import Theorems.hex_07.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra5
import Theorems.hex_8b.hex_0b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra6
import Theorems.hex_7c.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra7
import Theorems.hex_01.hex_64.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra8
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ))
    (hs2 : ¬ (0 ≤ (2522810 / 1155959 : ℝ) * a + (-125 / 31 : ℝ) * b + (2215 / 434 : ℝ) * m + (-10088653 / 2311918 : ℝ)))
    (hs30 : 0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ))
    (hs31 : ¬ (0 ≤ (11464100 / 2359861 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-1922140 / 2359861 : ℝ)))
    (hs33 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs34 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-321952 / 106743 : ℝ) * m + (3300212 / 889525 : ℝ)
  ·
    by_cases hs35 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (-96107 / 32844 : ℝ) * m + (288321 / 136850 : ℝ)
    ·
      have hq0 : 0 ≤ (125 / 17 : ℝ) * m + (-90 / 17 : ℝ) := by linarith
      have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ) := by linarith
      have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-321952 / 106743 : ℝ) * m + (3300212 / 889525 : ℝ) := by linarith
      have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (-96107 / 32844 : ℝ) * m + (288321 / 136850 : ℝ) := by linarith
      exact tetra2 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs37 : 0 ≤ (-25 / 3 : ℝ) * a + (-133175 / 14076 : ℝ) * m + (23801 / 2346 : ℝ)
      ·
        by_cases hs38 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (8048800 / 1558917 : ℝ) * m + (-3300212 / 519639 : ℝ)
        ·
          have hq0 : 0 ≤ (125 / 17 : ℝ) * m + (-90 / 17 : ℝ) := by linarith
          have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (-133175 / 14076 : ℝ) * m + (23801 / 2346 : ℝ) := by linarith
          have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (8048800 / 1558917 : ℝ) * m + (-3300212 / 519639 : ℝ) := by linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs40 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ)
          ·
            have hq0 : 0 ≤ (-125 / 18 : ℝ) * m + (125 / 18 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ) := by linarith
            have hq2 : 0 ≤ (-7675 / 496 : ℝ) * a + (6125 / 496 : ℝ) * b + (-221585 / 35712 : ℝ) * m + (266225 / 35712 : ℝ) := by linarith
            have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs42 : 0 ≤ (-345 / 98 : ℝ) * a + (3805 / 1008 : ℝ) * m + (-16699 / 7056 : ℝ)
            ·
              have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ) := by linarith
              have hq3 : 0 ≤ (-17380 / 26211 : ℝ) * a + (104750 / 26211 : ℝ) * b + (-20 / 3 : ℝ) * m + (16 / 3 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs44 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ)
              ·
                have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ) := by linarith
                have hq3 : 0 ≤ (-776250 / 96107 : ℝ) * a + (776250 / 96107 : ℝ) * b + (-25 / 4 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs46 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ)
                ·
                  have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-17380 / 26211 : ℝ) * a + (104750 / 26211 : ℝ) * b + (-20 / 3 : ℝ) * m + (16 / 3 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-2932500 / 672749 : ℝ) * a + (2932500 / 672749 : ℝ) * b + (25 / 7 : ℝ) * m + (-18 / 7 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-11464100 / 1249391 : ℝ) * a + (6658750 / 1249391 : ℝ) * b + (20 / 13 : ℝ) := by linarith
                  have hq3 : 0 ≤ (39883700 / 8745737 : ℝ) * a + (-6246250 / 8745737 : ℝ) * b + (-25 / 7 : ℝ) * m + (185 / 91 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs49 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ)
        ·
          have hq0 : 0 ≤ (-125 / 18 : ℝ) * m + (125 / 18 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ) := by linarith
          have hq2 : 0 ≤ (-7675 / 496 : ℝ) * a + (6125 / 496 : ℝ) * b + (-221585 / 35712 : ℝ) * m + (266225 / 35712 : ℝ) := by linarith
          have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs51 : 0 ≤ (-345 / 98 : ℝ) * a + (3805 / 1008 : ℝ) * m + (-16699 / 7056 : ℝ)
          ·
            by_cases hs52 : 0 ≤ (7675 / 1519 : ℝ) * a + (-125 / 31 : ℝ) * b + (31655 / 15624 : ℝ) * m + (-266225 / 109368 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 18 : ℝ) * m + (125 / 18 : ℝ) := by linarith
              have hq1 : 0 ≤ (-95 / 62 : ℝ) * a + (125 / 31 : ℝ) * b + (5105 / 4464 : ℝ) * m + (-5105 / 4464 : ℝ) := by linarith
              have hq2 : 0 ≤ (-345 / 98 : ℝ) * a + (3805 / 1008 : ℝ) * m + (-16699 / 7056 : ℝ) := by linarith
              have hq3 : 0 ≤ (7675 / 1519 : ℝ) * a + (-125 / 31 : ℝ) * b + (31655 / 15624 : ℝ) * m + (-266225 / 109368 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs54 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ)
              ·
                have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ) := by linarith
                have hq3 : 0 ≤ (-776250 / 96107 : ℝ) * a + (776250 / 96107 : ℝ) * b + (-25 / 4 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ) := by linarith
                have hq3 : 0 ≤ (-17380 / 26211 : ℝ) * a + (104750 / 26211 : ℝ) * b + (-20 / 3 : ℝ) * m + (16 / 3 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs57 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ)
            ·
              have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ) := by linarith
              have hq3 : 0 ≤ (-776250 / 96107 : ℝ) * a + (776250 / 96107 : ℝ) * b + (-25 / 4 : ℝ) * m + (25 / 4 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs59 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ)
              ·
                have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ) := by linarith
                have hq3 : 0 ≤ (-17380 / 26211 : ℝ) * a + (104750 / 26211 : ℝ) * b + (-20 / 3 : ℝ) * m + (16 / 3 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-2932500 / 672749 : ℝ) * a + (2932500 / 672749 : ℝ) * b + (25 / 7 : ℝ) * m + (-18 / 7 : ℝ) := by linarith
                have hq2 : 0 ≤ (-11464100 / 1249391 : ℝ) * a + (6658750 / 1249391 : ℝ) * b + (20 / 13 : ℝ) := by linarith
                have hq3 : 0 ≤ (39883700 / 8745737 : ℝ) * a + (-6246250 / 8745737 : ℝ) * b + (-25 / 7 : ℝ) * m + (185 / 91 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs62 : 0 ≤ (-25 / 3 : ℝ) * a + (-133175 / 14076 : ℝ) * m + (23801 / 2346 : ℝ)
    ·
      have hq0 : 0 ≤ (125 / 17 : ℝ) * m + (-90 / 17 : ℝ) := by linarith
      have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ) := by linarith
      have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (-133175 / 14076 : ℝ) * m + (23801 / 2346 : ℝ) := by linarith
      have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (8048800 / 1558917 : ℝ) * m + (-3300212 / 519639 : ℝ) := by linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs64 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ)
      ·
        have hq0 : 0 ≤ (-125 / 18 : ℝ) * m + (125 / 18 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ) := by linarith
        have hq2 : 0 ≤ (-7675 / 496 : ℝ) * a + (6125 / 496 : ℝ) * b + (-221585 / 35712 : ℝ) * m + (266225 / 35712 : ℝ) := by linarith
        have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ) := by linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs66 : 0 ≤ (-345 / 98 : ℝ) * a + (3805 / 1008 : ℝ) * m + (-16699 / 7056 : ℝ)
        ·
          by_cases hs67 : 0 ≤ (7675 / 1519 : ℝ) * a + (-125 / 31 : ℝ) * b + (31655 / 15624 : ℝ) * m + (-266225 / 109368 : ℝ)
          ·
            have hq0 : 0 ≤ (-125 / 18 : ℝ) * m + (125 / 18 : ℝ) := by linarith
            have hq1 : 0 ≤ (-95 / 62 : ℝ) * a + (125 / 31 : ℝ) * b + (5105 / 4464 : ℝ) * m + (-5105 / 4464 : ℝ) := by linarith
            have hq2 : 0 ≤ (-345 / 98 : ℝ) * a + (3805 / 1008 : ℝ) * m + (-16699 / 7056 : ℝ) := by linarith
            have hq3 : 0 ≤ (7675 / 1519 : ℝ) * a + (-125 / 31 : ℝ) * b + (31655 / 15624 : ℝ) * m + (-266225 / 109368 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs69 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ)
            ·
              have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ) := by linarith
              have hq3 : 0 ≤ (-776250 / 96107 : ℝ) * a + (776250 / 96107 : ℝ) * b + (-25 / 4 : ℝ) * m + (25 / 4 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ) := by linarith
              have hq3 : 0 ≤ (-17380 / 26211 : ℝ) * a + (104750 / 26211 : ℝ) * b + (-20 / 3 : ℝ) * m + (16 / 3 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs72 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ)
          ·
            have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ) := by linarith
            have hq2 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ) := by linarith
            have hq3 : 0 ≤ (-776250 / 96107 : ℝ) * a + (776250 / 96107 : ℝ) * b + (-25 / 4 : ℝ) * m + (25 / 4 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs74 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ)
            ·
              have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ) := by linarith
              have hq3 : 0 ≤ (-17380 / 26211 : ℝ) * a + (104750 / 26211 : ℝ) * b + (-20 / 3 : ℝ) * m + (16 / 3 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-2932500 / 672749 : ℝ) * a + (2932500 / 672749 : ℝ) * b + (25 / 7 : ℝ) * m + (-18 / 7 : ℝ) := by linarith
              have hq2 : 0 ≤ (-11464100 / 1249391 : ℝ) * a + (6658750 / 1249391 : ℝ) * b + (20 / 13 : ℝ) := by linarith
              have hq3 : 0 ≤ (39883700 / 8745737 : ℝ) * a + (-6246250 / 8745737 : ℝ) * b + (-25 / 7 : ℝ) * m + (185 / 91 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ))
    (hs2 : ¬ (0 ≤ (2522810 / 1155959 : ℝ) * a + (-125 / 31 : ℝ) * b + (2215 / 434 : ℝ) * m + (-10088653 / 2311918 : ℝ)))
    (hs30 : 0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ))
    (hs31 : ¬ (0 ≤ (11464100 / 2359861 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-1922140 / 2359861 : ℝ)))
    (hs33 : ¬ (0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs77 : 0 ≤ (-25 / 3 : ℝ) * a + (-133175 / 14076 : ℝ) * m + (23801 / 2346 : ℝ)
  ·
    by_cases hs78 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (8048800 / 1558917 : ℝ) * m + (-3300212 / 519639 : ℝ)
    ·
      have hq0 : 0 ≤ (125 / 17 : ℝ) * m + (-90 / 17 : ℝ) := by linarith
      have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ) := by linarith
      have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (-133175 / 14076 : ℝ) * m + (23801 / 2346 : ℝ) := by linarith
      have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (8048800 / 1558917 : ℝ) * m + (-3300212 / 519639 : ℝ) := by linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs80 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ)
      ·
        have hq0 : 0 ≤ (-125 / 18 : ℝ) * m + (125 / 18 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ) := by linarith
        have hq2 : 0 ≤ (-7675 / 496 : ℝ) * a + (6125 / 496 : ℝ) * b + (-221585 / 35712 : ℝ) * m + (266225 / 35712 : ℝ) := by linarith
        have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ) := by linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs82 : 0 ≤ (7675 / 1519 : ℝ) * a + (-125 / 31 : ℝ) * b + (31655 / 15624 : ℝ) * m + (-266225 / 109368 : ℝ)
        ·
          have hq0 : 0 ≤ (-125 / 18 : ℝ) * m + (125 / 18 : ℝ) := by linarith
          have hq1 : 0 ≤ (-95 / 62 : ℝ) * a + (125 / 31 : ℝ) * b + (5105 / 4464 : ℝ) * m + (-5105 / 4464 : ℝ) := by linarith
          have hq2 : 0 ≤ (-345 / 98 : ℝ) * a + (3805 / 1008 : ℝ) * m + (-16699 / 7056 : ℝ) := by linarith
          have hq3 : 0 ≤ (7675 / 1519 : ℝ) * a + (-125 / 31 : ℝ) * b + (31655 / 15624 : ℝ) * m + (-266225 / 109368 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs84 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ)
          ·
            have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ) := by linarith
            have hq2 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ) := by linarith
            have hq3 : 0 ≤ (-776250 / 96107 : ℝ) * a + (776250 / 96107 : ℝ) * b + (-25 / 4 : ℝ) * m + (25 / 4 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ) := by linarith
            have hq2 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ) := by linarith
            have hq3 : 0 ≤ (-17380 / 26211 : ℝ) * a + (104750 / 26211 : ℝ) * b + (-20 / 3 : ℝ) * m + (16 / 3 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs87 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ)
    ·
      have hq0 : 0 ≤ (-125 / 18 : ℝ) * m + (125 / 18 : ℝ) := by linarith
      have hq1 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ) := by linarith
      have hq2 : 0 ≤ (-7675 / 496 : ℝ) * a + (6125 / 496 : ℝ) * b + (-221585 / 35712 : ℝ) * m + (266225 / 35712 : ℝ) := by linarith
      have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ) := by linarith
      exact tetra4 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs89 : 0 ≤ (7675 / 1519 : ℝ) * a + (-125 / 31 : ℝ) * b + (31655 / 15624 : ℝ) * m + (-266225 / 109368 : ℝ)
      ·
        have hq0 : 0 ≤ (-125 / 18 : ℝ) * m + (125 / 18 : ℝ) := by linarith
        have hq1 : 0 ≤ (-95 / 62 : ℝ) * a + (125 / 31 : ℝ) * b + (5105 / 4464 : ℝ) * m + (-5105 / 4464 : ℝ) := by linarith
        have hq2 : 0 ≤ (-345 / 98 : ℝ) * a + (3805 / 1008 : ℝ) * m + (-16699 / 7056 : ℝ) := by linarith
        have hq3 : 0 ≤ (7675 / 1519 : ℝ) * a + (-125 / 31 : ℝ) * b + (31655 / 15624 : ℝ) * m + (-266225 / 109368 : ℝ) := by linarith
        exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs91 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ)
        ·
          have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ) := by linarith
          have hq2 : 0 ≤ (21725 / 34948 : ℝ) * a + (-261875 / 69896 : ℝ) * b + (25 / 4 : ℝ) * m + (-5 : ℝ) := by linarith
          have hq3 : 0 ≤ (-776250 / 96107 : ℝ) * a + (776250 / 96107 : ℝ) * b + (-25 / 4 : ℝ) * m + (25 / 4 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (862500 / 96107 : ℝ) * a + (-862500 / 96107 : ℝ) * b + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ) := by linarith
          have hq2 : 0 ≤ (-1994185 / 288321 : ℝ) * a + (624625 / 576642 : ℝ) * b + (65 / 12 : ℝ) * m + (-37 / 12 : ℝ) := by linarith
          have hq3 : 0 ≤ (-17380 / 26211 : ℝ) * a + (104750 / 26211 : ℝ) * b + (-20 / 3 : ℝ) * m + (16 / 3 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ))
    (hs2 : ¬ (0 ≤ (2522810 / 1155959 : ℝ) * a + (-125 / 31 : ℝ) * b + (2215 / 434 : ℝ) * m + (-10088653 / 2311918 : ℝ)))
    (hs30 : 0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ))
    (hs31 : ¬ (0 ≤ (11464100 / 2359861 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-1922140 / 2359861 : ℝ)))
    (hs33 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ))
    (hs2 : ¬ (0 ≤ (2522810 / 1155959 : ℝ) * a + (-125 / 31 : ℝ) * b + (2215 / 434 : ℝ) * m + (-10088653 / 2311918 : ℝ)))
    (hs30 : 0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ))
    (hs31 : ¬ (0 ≤ (11464100 / 2359861 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-1922140 / 2359861 : ℝ)))
    (hs33 : ¬ (0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
