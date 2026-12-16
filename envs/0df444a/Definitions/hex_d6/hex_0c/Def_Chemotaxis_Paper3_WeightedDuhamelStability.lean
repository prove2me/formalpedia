-- Prove2me | Definitions.hex_d6.hex_0c.Def_Chemotaxis_Paper3_WeightedDuhamelStability
-- name    : Chemotaxis_Paper3_WeightedDuhamelStability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:49.130378+00:00
-- url     : https://prove2.me/theorems/d60c8196-e25e-52bc-a5e2-2490fd57b830
-- title:
--   Scalar data for a weighted quadratic Duhamel estimate
-- statement:
--   For a real-valued size function on $\mathbb R$, this collection groups the scalar quantities obtained by taking the strong phase norm in the full diagonal Duhamel formula. The data comprise a smoothing exponent $\theta$, a smoothing rate $\omega$, a parameter $\delta$, a target rate $\rho$, linear and nonlinear constants, a datum size, a radius, and a positivity radius. The stated restrictions on the exponent and rates are
--   $$
--   0<\theta<1,\qquad 0<\rho<\omega.
--   $$
--
--   These quantities specify inputs for a scalar time-weighted estimate of the quadratic Duhamel term. The data alone do not assert decay of an orbit.
-- source:
--   Chemotaxis/Paper3/WeightedDuhamelStability.lean, lines 11-55, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_90.hex_96.Def_Chemotaxis_Paper3_IntervalDomainDuhamelConvolution
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
noncomputable section
/-- Scalar norm data obtained after taking the strong phase norm in the full
diagonal Duhamel formula. -/
structure WeightedQuadraticDuhamelData (size : ℝ → ℝ) where
  theta : ℝ
  smoothingRate : ℝ
  delta : ℝ
  rate : ℝ
  linearConst : ℝ
  nonlinearConst : ℝ
  datum : ℝ
  radius : ℝ
  positivityRadius : ℝ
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
  size_nonneg : ∀ t, 0 ≤ t → 0 ≤ size t
  size_continuous : ContinuousOn size (Set.Ici (0 : ℝ))
  source_integrable : ∀ t, 0 ≤ t →
    IntervalIntegrable
      (fun s : ℝ =>
        (t - s) ^ (-theta) * Real.exp (-smoothingRate * (t - s)) *
          size s ^ 2) volume 0 t
  size_zero_le : size 0 ≤ linearConst * datum
  /-- The Nemytskii estimate is valid only while the trajectory remains in
  the positive strong ball.  The bootstrap below supplies this premise; it is
  not an holds global quadratic hypothesis. -/
  duhamel_bound : ∀ t, 0 ≤ t →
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


