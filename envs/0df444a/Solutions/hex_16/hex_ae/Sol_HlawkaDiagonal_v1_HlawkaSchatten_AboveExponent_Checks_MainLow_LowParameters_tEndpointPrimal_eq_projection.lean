-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.tEndpointPrimal_eq_projection
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:12:47.531259+00:00
-- url     : https://prove2.me/submissions/74a47aaf-6ad5-4ab4-9c1b-86f9b111bace

import Definitions.hex_9f.hex_1a.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionConvexity
import Definitions.hex_c0.hex_2f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionEndpointBudgets
import Definitions.hex_11.hex_83.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionEndpoints
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_9d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowTIdentity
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
import Theorems.hex_07.hex_83.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_low_actual_power_reconstruction
import Theorems.hex_8a.hex_64.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tProjectionCurve_endpoint_power
import Theorems.hex_a4.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tProjectionCurve_mem
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The original curve equals the reciprocal power of its exact endpoint entry, including axes. -/
private theorem low_curve_endpoint_reconstruction {s G rho : ℝ} (hs : 0 < s)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 ≤ rho) :
    tProjectionCurve s G (rho ^ (1 / s)) = tEndpointPower rho G ^ (1 / s) ∧
      tProjectionCurve s G (rho ^ (1 / s)) ^ (s + 1) =
        tEndpointPower rho G ^ (1 + 1 / s) := by
  have he := tProjectionCurve_endpoint_power hs hG hrho
  have hn : 0 ≤ tProjectionCurve s G (rho ^ (1 / s)) := by
    unfold tProjectionCurve
    exact Real.rpow_nonneg (add_nonneg hG.1
      (mul_nonneg (sub_nonneg.mpr hG.2) (Real.rpow_nonneg (Real.rpow_nonneg hrho _) _))) _
  have h := low_actual_power_reconstruction hs hn
  rw [he] at h
  exact ⟨h.1.symm, h.2.symm⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The canonical endpoint primal is exactly the original projected T score, with no replacement rows. -/
theorem _root_.solution (P : LowParameters) {s rho : ℝ}
    (hs : 0 < s) (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (G : Fin 3 → ℝ)
    (hG : ∀ j, G j ∈ Set.Icc (0 : ℝ) 1) :
    P.tEndpointPrimal (1 / s) rho G =
      tProjectionScore s (s + 1) G (fun j => (P.C j.castSucc 2 : ℝ))
        (fun j => (P.e j.castSucc : ℝ)) (P.C 3 2 : ℝ) (rho ^ (1 / s)) := by
  have hH : rho ^ (1 / s) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hrho.1 _, Real.rpow_le_one hrho.1 hrho.2 (one_div_nonneg.mpr hs.le)⟩
  have hc (j : Fin 3) := low_curve_endpoint_reconstruction hs (hG j) hrho.1
  have hcap (j : Fin 3) : min 1 (tEndpointPower rho (G j) ^ (1 + 1 / s)) =
      tProjectionCurve s (G j) (rho ^ (1 / s)) ^ (s + 1) := by
    rw [← (hc j).2]
    exact min_eq_right (Real.rpow_le_one (tProjectionCurve_mem hs (hG j) hH).1
      (tProjectionCurve_mem hs (hG j) hH).2 (by linarith only [hs]))
  unfold LowParameters.tEndpointPrimal tProjectionScore
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← (hc j).1, hcap j]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
