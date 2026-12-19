-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpReciprocal_le_upperCurve
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:36:40.557047+00:00
-- url     : https://prove2.me/submissions/f26ccdcc-3e73-4485-8ccb-343a8409c5bd

import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_e1.hex_83.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveData
import Definitions.hex_28.hex_db.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveValues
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
import Theorems.hex_35.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Reduction_TrialUpperBounds_certificate_batch_001
import Theorems.hex_ee.hex_0b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_curveRowCheck_cost_negative
import Theorems.hex_38.hex_29.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_curveTrialTable_checks
import Theorems.hex_34.hex_e3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_of_cyclicCost_nonpos
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The rational lower curve knot is strictly below the actual threshold. -/
private theorem criticalExponent_gt_65_24 : (65 / 24 : ℝ) < criticalExponent := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Reduction.TrialUpperBounds.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem curvePart_cover (j : Fin 4) (p : ℝ)
    (hlo : (curveKnotS j.castSucc : ℝ) + 1 ≤ p)
    (hhi : p ≤ (curveKnotS (curveNext j) : ℝ) + 1) :
    ∃ r : Fin 4, p ∈ Set.Icc ((curveLeft j r : ℚ) + 1 : ℝ)
      ((curveRight j r : ℚ) + 1 : ℝ) := by
  have hleft : curveLeft j 0 = curveKnotS j.castSucc := by
    simp [curveLeft]
  have hlink01 : curveRight j 0 = curveLeft j 1 := by
    norm_num [curveRight, curveLeft]
  have hlink12 : curveRight j 1 = curveLeft j 2 := by
    norm_num [curveRight, curveLeft]
    ring
  have hlink23 : curveRight j 2 = curveLeft j 3 := by
    norm_num [curveRight, curveLeft]
    ring
  have hright : curveRight j 3 = curveKnotS (curveNext j) := by
    norm_num [curveRight, curveLeft]
    ring
  by_cases h0 : p ≤ ((curveRight j 0 : ℚ) + 1 : ℝ)
  · refine ⟨0, ?_, h0⟩
    simpa only [hleft] using hlo
  by_cases h1 : p ≤ ((curveRight j 1 : ℚ) + 1 : ℝ)
  · refine ⟨1, ?_, h1⟩
    rw [← hlink01]
    exact (lt_of_not_ge h0).le
  by_cases h2 : p ≤ ((curveRight j 2 : ℚ) + 1 : ℝ)
  · refine ⟨2, ?_, h2⟩
    rw [← hlink12]
    exact (lt_of_not_ge h1).le
  refine ⟨3, ?_, ?_⟩
  · rw [← hlink23]
    exact (lt_of_not_ge h2).le
  · simpa only [hright] using hhi
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem curvePieces_cover (p : ℝ) (hlo : (65 / 24 : ℝ) < p)
    (hhi : p ≤ (17 / 4 : ℝ)) :
    ∃ j : Fin 4, (curveKnotS j.castSucc : ℝ) + 1 ≤ p ∧
      p ≤ (curveKnotS (curveNext j) : ℝ) + 1 ∧
      reciprocalCurveAffine (curveKnotS j.castSucc : ℝ)
        (curveKnotS (curveNext j) : ℝ) (curveKnotL j.castSucc : ℝ)
        (curveKnotL (curveNext j) : ℝ) p = actualReciprocalUpperCurve p := by
  have hcast2 : Fin.castSucc (2 : Fin 4) = (2 : Fin 5) := rfl
  have hcast3 : Fin.castSucc (3 : Fin 4) = (3 : Fin 5) := rfl
  by_cases h0 : p - 1 ≤ 19 / 10
  · refine ⟨0, ?_, ?_, ?_⟩
    · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, curveKnotS]
      linarith only [hlo]
    · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, curveKnotS, curveNext]
      linarith only [h0]
    · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, actualReciprocalUpperCurve, h0, curveKnotS, curveKnotL, curveNext]
  by_cases h1 : p - 1 ≤ 11 / 5
  · refine ⟨1, ?_, ?_, ?_⟩
    · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, curveKnotS]
      linarith only [h0]
    · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, curveKnotS, curveNext]
      linarith only [h1]
    · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, actualReciprocalUpperCurve, h0, h1, curveKnotS, curveKnotL, curveNext]
  by_cases h2 : p - 1 ≤ 13 / 5
  · refine ⟨2, ?_, ?_, ?_⟩
    · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, curveKnotS]
      linarith only [h1]
    · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, curveKnotS, curveNext]
      linarith only [h2]
    · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, actualReciprocalUpperCurve, h0, h1, h2, curveKnotS, curveKnotL, curveNext]
  refine ⟨3, ?_, ?_, ?_⟩
  · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, curveKnotS]
    linarith only [h2]
  · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, curveKnotS, curveNext]
    exact hhi
  · norm_num [hcast2, hcast3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, actualReciprocalUpperCurve, h0, h1, h2, curveKnotS, curveKnotL, curveNext]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- A checked table pays every original closed part and every knot join. -/
private theorem sharpReciprocal_le_upperCurve_of_fences
    (table : Fin 4 → Fin 4 → CurveTrialFences)
    (h : ∀ j r, curveRowCheck j r (table j r) = true)
    {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ (17/4 : ℝ)) :
    sharpReciprocal p ≤ actualReciprocalUpperCurve p := by
  obtain ⟨j, hlo, hhi, he⟩ := curvePieces_cover p (criticalExponent_gt_65_24.trans hp) hp4
  obtain ⟨r, hr⟩ := curvePart_cover j p hlo hhi
  have hz : (curveTrial j r : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    fin_cases j <;> fin_cases r <;> norm_num [curveTrial, curveKnotZ, curveNext]
  have hc := curveRowCheck_cost_negative (h j r) hr
  rw [← he]
  exact sharpReciprocal_le_of_cyclicCost_nonpos (two_lt_criticalExponent.trans hp) hz hc.le
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The actual upper curve uses the literal table and all sixteen paid row checks. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) : sharpReciprocal p ≤ actualReciprocalUpperCurve p := by
  exact sharpReciprocal_le_upperCurve_of_fences curveTrialTable curveTrialTable_checks hp hp4
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
