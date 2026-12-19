-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part4
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:05:14.851972+00:00
-- url     : https://prove2.me/submissions/5b64ef3e-2780-4e27-ab42-8ae1c0f5680d

import Definitions.hex_b7.hex_71.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell15Final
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
import Theorems.hex_7b.hex_ab.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_tetra10
import Theorems.hex_0d.hex_4c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_tetra11
import Theorems.hex_34.hex_ff.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_tetra13
import Theorems.hex_78.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_tetra4
import Theorems.hex_65.hex_2f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_tetra5
import Theorems.hex_df.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_tetra6
import Theorems.hex_aa.hex_6d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_tetra7
import Theorems.hex_45.hex_34.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_tetra8
import Theorems.hex_88.hex_6e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-36075 / 6517 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (405 / 133 : ℝ)))
    (hs81 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ))
    (hs82 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ))
    (hs83 : ¬ (0 ≤ (-16760 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2912 / 627 : ℝ)))
    (hs85 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ))
    (hs86 : ¬ (0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ)))
    (hs88 : ¬ (0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)))
    (hs90 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ))
    (hs91 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ))
    (hs92 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
  have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
  have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
  have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
  exact tetra4 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-36075 / 6517 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (405 / 133 : ℝ)))
    (hs81 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ))
    (hs82 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ))
    (hs83 : ¬ (0 ≤ (-16760 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2912 / 627 : ℝ)))
    (hs85 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ))
    (hs86 : ¬ (0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ)))
    (hs88 : ¬ (0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)))
    (hs90 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ))
    (hs91 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ))
    (hs92 : ¬ (0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs94 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
  ·
    by_cases hs95 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
    ·
      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
      have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
      have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
      have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
      exact tetra5 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs97 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ)
      ·
        have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
        have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
        have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
        have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
        exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs99 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
        ·
          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
          have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
          have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs101 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
          ·
            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
            have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
            have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs103 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
            ·
              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
              have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs105 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs107 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                  have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                  have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs110 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
    ·
      by_cases hs111 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ)
      ·
        by_cases hs112 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ)
        ·
          have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
          have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs114 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
          ·
            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs116 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
            ·
              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
              have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
              have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs118 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
              ·
                have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs120 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ)
                ·
                  by_cases hs121 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs123 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                      have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                      have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                  have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                  have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs127 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
        ·
          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
          have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
          have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs129 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
          ·
            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
            have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
            have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs131 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
            ·
              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
              have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs133 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ)
              ·
                by_cases hs134 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs136 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                    have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                    have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                    have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                exact tetra13 a b m hq0 hq1 hq2 hq3
    ·
      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
      have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
      have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
      have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
      exact tetra13 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-36075 / 6517 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (405 / 133 : ℝ)))
    (hs81 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ))
    (hs82 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ))
    (hs83 : ¬ (0 ≤ (-16760 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2912 / 627 : ℝ)))
    (hs85 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ))
    (hs86 : ¬ (0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ)))
    (hs88 : ¬ (0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)))
    (hs90 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ))
    (hs91 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ))
    (hs92 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-36075 / 6517 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (405 / 133 : ℝ)))
    (hs81 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ))
    (hs82 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ))
    (hs83 : ¬ (0 ≤ (-16760 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2912 / 627 : ℝ)))
    (hs85 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ))
    (hs86 : ¬ (0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ)))
    (hs88 : ¬ (0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)))
    (hs90 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ))
    (hs91 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ))
    (hs92 : ¬ (0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
