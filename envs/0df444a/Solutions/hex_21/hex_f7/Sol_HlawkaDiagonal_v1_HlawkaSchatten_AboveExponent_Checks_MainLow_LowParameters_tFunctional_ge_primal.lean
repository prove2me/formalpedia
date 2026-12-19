-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.tFunctional_ge_primal
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T01:13:18.260896+00:00
-- url     : https://prove2.me/submissions/ed23e6d1-030c-4020-9a77-efde5bd837aa

import Definitions.hex_64.hex_6f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_LowActualExponent
import Definitions.hex_c0.hex_2f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionEndpointBudgets
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_6a.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
import Definitions.hex_02.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowScalarFunctional
import Definitions.hex_9d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowTIdentity
import Definitions.hex_83.hex_1d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualArguments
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
import Theorems.hex_62.hex_9c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_endpoint_real_mem
import Theorems.hex_3e.hex_c8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_real_coefficients_nonneg
import Theorems.hex_07.hex_f4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_one_ninth_affine_diagonal_lower
import Theorems.hex_e9.hex_cc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tEndpointPower_primed_nonpos
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The literal endpoint diagonal lower bound is paid at every original closed endpoint. -/
private theorem LowParameters.endpoint_diagonal_lower (P : LowParameters) (b : Fin 2)
    {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) :
    (if P.endpoints b = 0 then (0 : ℝ)
      else (1 - (11 / 5 : ℝ) * (t - 1 / 2)) / 3) ≤ (P.endpoints b : ℝ) ^ t := by
  have ht0 : 0 < t := by linarith only [ht]
  fin_cases b <;> cases h : P.kind
  all_goals
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, LowParameters.endpoints, h, Real.zero_rpow ht0.ne', Real.one_rpow]
  all_goals first | exact one_ninth_affine_diagonal_lower ht | linarith only [ht]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- At an original nonconstant endpoint the full functional has exactly its original angular excess. -/
private theorem LowParameters.tFunctional_excess_identity (P : LowParameters) {t : ℝ}
    (ht : 0 < t) (rho : ℚ) (hrho : rho ≠ 1) (G : Fin 3 → ℝ) :
    P.tFunctional t rho (threeNatArguments (fun j => tEndpointPower (rho : ℝ) (G j))) =
      P.tEndpointPrimal t (rho : ℝ) G -
        ((if rho = 0 then P.weights 2 else P.weights 3 : ℚ) : ℝ) * t *
          (lowTrialLine t * tEndpointPower (rho : ℝ) (G 0) +
            (2 - lowTrialLine t) *
              (tEndpointPower (rho : ℝ) (G 1) + tEndpointPower (rho : ℝ) (G 2)) -
                (2 + (2 - lowTrialLine t) * (rho : ℝ))) +
      (P.C 3 2 : ℝ) * ((rho : ℝ) ^ t -
        (if rho = 0 then 0 else (1 - (11 / 5 : ℝ) * (t - 1 / 2)) / 3)) := by
  by_cases hz : rho = 0
  all_goals
    simp only [LowParameters.tFunctional, hrho, hz, ite_true, ite_false, LowParameters.tEndpointPrimal,
      LowParameters.scalarFunctional, Fin.sum_univ_three, threeNatArguments]
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, lowPenaltyAlpha, lowPenaltyBeta]
    unfold lowTrialLine
    field_simp [ht.ne']
    <;> ring_nf <;> norm_num <;> ring <;> simp <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The original endpoint angular budget pays the entire T score without new row constraints. -/
theorem _root_.solution (P : LowParameters) (hP : P.Admissible)
    (b : Fin 2) {t ell : ℝ} (ht : (1 / 2 : ℝ) ≤ t)
    (hell : ell < 2) (hprime : ell ≤ lowTrialLine t) (G : Fin 3 → ℝ)
    (hG : ∀ j, G j ∈ Set.Icc (0 : ℝ) 1)
    (hbudget : ell * G 0 + (2 - ell) * (G 1 + G 2) = 2) :
    P.tEndpointPrimal t (P.endpoints b : ℝ) G ≤
      P.tFunctional t (P.endpoints b)
        (threeNatArguments (fun j => tEndpointPower (P.endpoints b : ℝ) (G j))) := by
  have ht0 : 0 < t := by linarith only [ht]
  by_cases hr : P.endpoints b = 1
  · simp [LowParameters.tEndpointPrimal, LowParameters.tFunctional, hr,
      tEndpointPower, Fin.sum_univ_three, Fin.sum_univ_four]
    <;> ring <;> simp
  · have hw2 : (0 : ℝ) ≤ (P.weights 2 : ℝ) := by exact_mod_cast hP.2.1 2
    have hw3 : (0 : ℝ) ≤ (P.weights 3 : ℝ) := by exact_mod_cast hP.2.1 3
    have hD : 0 ≤ ((if P.endpoints b = 0 then P.weights 2 else P.weights 3 : ℚ) : ℝ) * t := by
      by_cases hz : P.endpoints b = 0
      · simp only [hz, ite_true]
        exact mul_nonneg hw2 ht0.le
      · simp only [hz, ite_false]
        exact mul_nonneg hw3 ht0.le
    have hn := tEndpointPower_primed_nonpos hell hprime hD
      (P.endpoint_real_mem b) (hG 0) hbudget
    have hd := mul_le_mul_of_nonneg_left (P.endpoint_diagonal_lower b ht)
      (P.real_coefficients_nonneg hP 3 2)
    rw [P.tFunctional_excess_identity ht0 (P.endpoints b) hr G]
    nlinarith only [hn, hd]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
