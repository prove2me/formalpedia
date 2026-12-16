-- Prove2me | Definitions.hex_67.hex_82.Def_Chemotaxis_Paper3_FiniteWeightedDuhamelStability
-- name    : Chemotaxis_Paper3_FiniteWeightedDuhamelStability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:42.972434+00:00
-- url     : https://prove2.me/theorems/67820819-9d74-5d2e-9b18-c85fc46f8c86
-- title:
--   Finite-horizon data for weighted quadratic Duhamel estimates
-- statement:
--   The scalar data describe a time-dependent size on $[0,H)$ with a smoothing exponent $\theta$, a smoothing decay rate $\sigma$, a target rate $\lambda$, a smallness parameter, linear and nonlinear constants, a datum size, and two radii, one for the size bound and one for positivity. The visible restrictions are
--   $$
--   H>0,\qquad 0<\theta<1,\qquad 0<\lambda<\sigma.
--   $$
--   The excerpt does not display the remaining conditions on these data.
--
--   This definition collects the quantities used to formulate a finite-horizon weighted estimate with a quadratic Duhamel term.
-- source:
--   Chemotaxis/Paper3/FiniteWeightedDuhamelStability.lean, lines 83-125, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_90.hex_96.Def_Chemotaxis_Paper3_IntervalDomainDuhamelConvolution
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
noncomputable section
/-- Scalar norm data on the open finite horizon `[0,H)`. -/
structure FiniteWeightedQuadraticDuhamelData (size : ℝ → ℝ) where
  horizon : ℝ
  theta : ℝ
  smoothingRate : ℝ
  delta : ℝ
  rate : ℝ
  linearConst : ℝ
  nonlinearConst : ℝ
  datum : ℝ
  radius : ℝ
  positivityRadius : ℝ
  horizon_pos : 0 < horizon
  theta_pos : 0 < theta
  theta_lt_one : theta < 1
  rate_pos : 0 < rate
  rate_lt_smoothingRate : rate < smoothingRate
  rate_le_delta : rate ≤ delta
  linearConst_nonneg : 0 ≤ linearConst
  nonlinearConst_nonneg : 0 ≤ nonlinearConst
  datum_nonneg : 0 ≤ datum
  radius_pos : 0 < radius
  positivityRadius_pos : 0 < positivityRadius
  radius_le_positivityRadius : radius ≤ positivityRadius
  size_nonneg : ∀ t, 0 ≤ t → t < horizon → 0 ≤ size t
  size_continuous : ContinuousOn size (Set.Ico (0 : ℝ) horizon)
  source_integrable : ∀ t, 0 ≤ t → t < horizon →
    IntervalIntegrable
      (fun s : ℝ =>
        (t - s) ^ (-theta) * Real.exp (-smoothingRate * (t - s)) *
          size s ^ 2) volume 0 t
  size_zero_le : size 0 ≤ linearConst * datum
  duhamel_bound : ∀ t, 0 ≤ t → t < horizon →
    (∀ s ∈ Set.Icc (0 : ℝ) t, size s ≤ positivityRadius) →
      size t ≤
        linearConst * Real.exp (-delta * t) * datum +
          nonlinearConst * (∫ s in (0 : ℝ)..t,
            (t - s) ^ (-theta) * Real.exp (-smoothingRate * (t - s)) *
              size s ^ 2)
  datum_small : linearConst * datum ≤ radius / 2
  quadratic_small :
    nonlinearConst * radius ^ 2 *
      reservedSingularKernelMass theta (smoothingRate - rate) ≤ radius / 4
end
end Chemotaxis.Paper3
end


