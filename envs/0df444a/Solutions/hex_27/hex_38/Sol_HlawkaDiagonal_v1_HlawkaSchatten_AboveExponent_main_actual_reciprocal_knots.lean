-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.main_actual_reciprocal_knots
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:34:58.345592+00:00
-- url     : https://prove2.me/submissions/36d3f51b-4667-4941-9eb9-3b3f86650f67

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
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
import Theorems.hex_2c.hex_2d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_main_adjacent_reciprocal_order
import Theorems.hex_22.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_upperCurve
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
private theorem main_actual_adjacent_knots (p : ℝ) (hlo : (65 / 24 : ℝ) < p)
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
/-- The actual parameter and its original upper curve use SAME closed two-knot mixing weights. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4) :
    ∃ (j : Fin 4) (a b : ℝ),0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧
      1/(p-1)=a*(1/(curveKnotS (curveNext j):ℝ))+b*(1/(curveKnotS j.castSucc:ℝ)) ∧
      actualReciprocalUpperCurve p=a*(curveKnotL (curveNext j):ℝ)+b*(curveKnotL j.castSucc:ℝ) ∧
      sharpReciprocal p ≤ a*(curveKnotL (curveNext j):ℝ)+b*(curveKnotL j.castSucc:ℝ) := by
  obtain ⟨j,hlo,hhi,he⟩ := main_actual_adjacent_knots p (criticalExponent_gt_65_24.trans hp) hp4
  let t := 1/(p-1)
  let t0 := 1/(curveKnotS (curveNext j):ℝ)
  let t1 := 1/(curveKnotS j.castSucc:ℝ)
  have hord := main_adjacent_reciprocal_order j
  have hden : 0 < t1-t0 := sub_pos.mpr hord.2
  have hs : 0 < p-1 := by linarith only [two_lt_criticalExponent,hp]
  have hs0 : 0 < (curveKnotS j.castSucc:ℝ) := by fin_cases j <;> norm_num [curveKnotS]
  have ht0 : t0 ≤ t := one_div_le_one_div_of_le hs (by linarith only [hhi])
  have ht1 : t ≤ t1 := one_div_le_one_div_of_le hs0 (by linarith only [hlo])
  let a := (t1-t)/(t1-t0)
  let b := (t-t0)/(t1-t0)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht1) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht0) hden.le
  have hab : a+b=1 := by dsimp only [a,b];field_simp [hden.ne'];ring
  have ht : t=a*t0+b*t1 := by dsimp only [a,b];field_simp [hden.ne'];ring
  have hc : actualReciprocalUpperCurve p=a*(curveKnotL (curveNext j):ℝ)+b*(curveKnotL j.castSucc:ℝ) := by
    rw [← he]
    change (curveKnotL j.castSucc:ℝ)+((curveKnotL (curveNext j):ℝ)-(curveKnotL j.castSucc:ℝ))*
      (t-t1)/(t0-t1)=_
    have hn : t0-t1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hord.2)
    dsimp only [a,b]
    field_simp [hden.ne',hn]
    ring
  refine ⟨j,a,b,ha,hb,hab,ht,hc,?_⟩
  rw [← hc]
  exact sharpReciprocal_le_upperCurve hp hp4
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
