-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.main_low_boxes_cover
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:20:59.917485+00:00
-- url     : https://prove2.me/submissions/19f2b020-4c73-46be-b393-2f5aa639fbf2

import Definitions.hex_88.hex_58.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowBoxes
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

/-- The original closed length boxes and their original projection tags cover the whole ordered domain. -/
theorem _root_.solution {a b m rho : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (hba : b ≤ a) :
    ∃ i : Fin 21, (mainLowBoxes i).Contains a b m rho := by
  rcases ha with ⟨ha0, ha1⟩
  rcases hb with ⟨hb0, hb1⟩
  rcases hm with ⟨hm0, hm1⟩
  rcases hrho with ⟨hr0, hr1⟩
  by_cases h20 : m ≤ (23 / 50 : ℝ)
  · by_cases h19 : rho ≤ (1 / 9 : ℝ)
    · by_cases h7 : a ≤ (16 / 25 : ℝ)
      · refine ⟨(0 : Fin 21), ?_⟩
        change (⟨0, (0 / 1), (16 / 25), (0 / 1), (16 / 25), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
        norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
      · by_cases h6 : a ≤ (21 / 25 : ℝ)
        · by_cases h2 : b ≤ (19 / 50 : ℝ)
          · refine ⟨(1 : Fin 21), ?_⟩
            change (⟨0, (16 / 25), (21 / 25), (0 / 1), (19 / 50), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
            norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
          · by_cases h1 : b ≤ (16 / 25 : ℝ)
            · refine ⟨(2 : Fin 21), ?_⟩
              change (⟨0, (16 / 25), (21 / 25), (19 / 50), (16 / 25), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
              norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
            · refine ⟨(3 : Fin 21), ?_⟩
              change (⟨0, (16 / 25), (21 / 25), (16 / 25), (21 / 25), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
              norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
        · by_cases h5 : b ≤ (6 / 25 : ℝ)
          · refine ⟨(4 : Fin 21), ?_⟩
            change (⟨0, (21 / 25), (1 / 1), (0 / 1), (6 / 25), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
            norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
          · by_cases h4 : b ≤ (12 / 25 : ℝ)
            · refine ⟨(5 : Fin 21), ?_⟩
              change (⟨0, (21 / 25), (1 / 1), (6 / 25), (12 / 25), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
              norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
            · by_cases h3 : b ≤ (18 / 25 : ℝ)
              · refine ⟨(6 : Fin 21), ?_⟩
                change (⟨0, (21 / 25), (1 / 1), (12 / 25), (18 / 25), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
                norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
              · refine ⟨(7 : Fin 21), ?_⟩
                change (⟨0, (21 / 25), (1 / 1), (18 / 25), (1 / 1), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
                norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
    · by_cases h11 : a ≤ (3 / 5 : ℝ)
      · refine ⟨(8 : Fin 21), ?_⟩
        change (⟨1, (0 / 1), (3 / 5), (0 / 1), (3 / 5), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
        norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
      · by_cases h10 : b ≤ (6 / 25 : ℝ)
        · refine ⟨(9 : Fin 21), ?_⟩
          change (⟨1, (3 / 5), (1 / 1), (0 / 1), (6 / 25), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
          norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
        · by_cases h9 : b ≤ (43 / 100 : ℝ)
          · refine ⟨(10 : Fin 21), ?_⟩
            change (⟨1, (3 / 5), (1 / 1), (6 / 25), (43 / 100), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
            norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
          · by_cases h8 : b ≤ (63 / 100 : ℝ)
            · refine ⟨(11 : Fin 21), ?_⟩
              change (⟨1, (3 / 5), (1 / 1), (43 / 100), (63 / 100), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
              norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
            · refine ⟨(12 : Fin 21), ?_⟩
              change (⟨1, (3 / 5), (1 / 1), (63 / 100), (1 / 1), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains a b m rho
              norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
  · by_cases h18 : a ≤ (2 / 5 : ℝ)
    · by_cases h12 : m ≤ (18 / 25 : ℝ)
      · refine ⟨(13 : Fin 21), ?_⟩
        change (⟨2, (0 / 1), (2 / 5), (0 / 1), (2 / 5), (23 / 50), (18 / 25)⟩ : MainLowBox).Contains a b m rho
        norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
      · refine ⟨(14 : Fin 21), ?_⟩
        change (⟨2, (0 / 1), (2 / 5), (0 / 1), (2 / 5), (18 / 25), (1 / 1)⟩ : MainLowBox).Contains a b m rho
        norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
    · by_cases h17 : a ≤ (13 / 20 : ℝ)
      · by_cases h14 : b ≤ (8 / 25 : ℝ)
        · by_cases h13 : m ≤ (18 / 25 : ℝ)
          · refine ⟨(15 : Fin 21), ?_⟩
            change (⟨2, (2 / 5), (13 / 20), (0 / 1), (8 / 25), (23 / 50), (18 / 25)⟩ : MainLowBox).Contains a b m rho
            norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
          · refine ⟨(16 : Fin 21), ?_⟩
            change (⟨2, (2 / 5), (13 / 20), (0 / 1), (8 / 25), (18 / 25), (1 / 1)⟩ : MainLowBox).Contains a b m rho
            norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
        · refine ⟨(17 : Fin 21), ?_⟩
          change (⟨2, (2 / 5), (13 / 20), (8 / 25), (13 / 20), (23 / 50), (1 / 1)⟩ : MainLowBox).Contains a b m rho
          norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
      · by_cases h16 : b ≤ (23 / 100 : ℝ)
        · refine ⟨(18 : Fin 21), ?_⟩
          change (⟨2, (13 / 20), (1 / 1), (0 / 1), (23 / 100), (23 / 50), (1 / 1)⟩ : MainLowBox).Contains a b m rho
          norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
        · by_cases h15 : b ≤ (13 / 25 : ℝ)
          · refine ⟨(19 : Fin 21), ?_⟩
            change (⟨2, (13 / 20), (1 / 1), (23 / 100), (13 / 25), (23 / 50), (1 / 1)⟩ : MainLowBox).Contains a b m rho
            norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
          · refine ⟨(20 : Fin 21), ?_⟩
            change (⟨2, (13 / 20), (1 / 1), (13 / 25), (1 / 1), (23 / 50), (1 / 1)⟩ : MainLowBox).Contains a b m rho
            norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] <;> (repeat' constructor) <;> linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
