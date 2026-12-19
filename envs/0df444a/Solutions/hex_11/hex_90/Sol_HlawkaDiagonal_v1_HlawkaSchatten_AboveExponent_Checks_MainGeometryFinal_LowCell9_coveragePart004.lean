-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:30:25.962847+00:00
-- url     : https://prove2.me/submissions/84f6dca0-9faf-4371-bb53-f046663d0bbd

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
import Theorems.hex_46.hex_8d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra15
import Theorems.hex_33.hex_fc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra16
import Theorems.hex_4d.hex_18.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra17
import Theorems.hex_9e.hex_6c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra2
import Theorems.hex_8d.hex_78.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra3
import Theorems.hex_bc.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra4
import Theorems.hex_6c.hex_3f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra5
import Theorems.hex_b1.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra6
import Theorems.hex_3c.hex_a9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra7
import Theorems.hex_b5.hex_f4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra8
import Theorems.hex_0d.hex_fc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra9
import Theorems.hex_d9.hex_b7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart004_part1
import Theorems.hex_a5.hex_d8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart004_part2
import Theorems.hex_30.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart004_part3
import Theorems.hex_6d.hex_8e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart004_part4
import Theorems.hex_5c.hex_06.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart004_part5
import Theorems.hex_9d.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart004_part6
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
theorem _root_.solution (a b m : ℝ)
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
    (hs249 : 0 ≤ (113 / 330 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) * m + (-2539 / 1650 : ℝ))
    (hs250 : ¬ (0 ≤ (-1453 / 792 : ℝ) * a + (-25 / 6 : ℝ) * b + (2773 / 1320 : ℝ)))
    : ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  by_cases hs508 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ)
  ·
    by_cases hs509 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ)
    ·
      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part1).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs509
    ·
      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part1).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs509
  ·
    by_cases hs530 : 0 ≤ (211949 / 120528 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-79181 / 120528 : ℝ)
    ·
      by_cases hs531 : 0 ≤ (188075 / 120528 : ℝ) * a + (29675 / 3348 : ℝ) * b + (-4225 / 837 : ℝ) * m + (-164603 / 120528 : ℝ)
      ·
        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part2).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530 hs531
      ·
        by_cases hs533 : 0 ≤ (33419 / 7704 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-18515 / 7704 : ℝ)
        ·
          by_cases hs534 : 0 ≤ (-5298725 / 3551544 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (1979525 / 3551544 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part2).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530 hs531 hs533 hs534
          ·
            by_cases hs536 : 0 ≤ (-5 / 2 : ℝ) * a + (-13610 / 4359 : ℝ) * b + (10 / 3 : ℝ) * m + (74801 / 43590 : ℝ)
            ·
              by_cases hs537 : 0 ≤ (33860 / 4359 : ℝ) * b + (-10 / 3 : ℝ) * m + (-7213 / 21795 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part3).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530 hs531 hs533 hs534 hs536 hs537
              ·
                by_cases hs539 : 0 ≤ (-115 / 28 : ℝ) * a + (26835 / 10171 : ℝ) * b + (15 / 7 : ℝ) * m + (506153 / 203420 : ℝ)
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part3).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530 hs531 hs533 hs534 hs536 hs537 hs539
                ·
                  by_cases hs565 : 0 ≤ (-475 / 461 : ℝ) * a + (3965000 / 669833 : ℝ) * b + (1250 / 461 : ℝ) * m + (-427067 / 669833 : ℝ)
                  ·
                    exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part4).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530 hs531 hs533 hs534 hs536 hs537 hs539 hs565
                  ·
                    exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part4).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530 hs531 hs533 hs534 hs536 hs537 hs539 hs565
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part5).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530 hs531 hs533 hs534 hs536
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part5).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530 hs531 hs533
    ·
      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coveragePart004_part6) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs508 hs530
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
