-- Prove2me | Definitions.hex_0b.hex_4d.Def_Chemotaxis_Paper3_IntervalDomainMinimalSignalEnergy
-- name    : Chemotaxis_Paper3_IntervalDomainMinimalSignalEnergy
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:22.358201+00:00
-- url     : https://prove2.me/theorems/0b4d4adc-663b-5605-84a7-28c5cb0fe2d5
-- title:
--   Diagonal signal pairing and residual gradient coefficient
-- statement:
--   On the unit interval, the density and signal perturbations from $(u_*,v_*)$ define a pointwise product, its time derivative integrand, and the integrated pairing $P$. The collection also defines the residual gradient coefficient $D$ using the upper density bound $\bar u$ and lower signal bound $v_{\mathrm{low}}$.
--   $$
--   \begin{aligned}
--   P(s)&=\int_0^1 (u(s,y)-u_*)(v(s,y)-v_*)\,dy,\\
--   I(s,y)&=\partial_s u(s,y)(v(s,y)-v_*)+(u(s,y)-u_*)\partial_s v(s,y),\\
--   D&=\mu-\frac{\nu\chi_0\bar u}{(1+v_{\mathrm{low}})^\beta}.
--   \end{aligned}
--   $$
--
--   The pairing and its product rule integrand specify the signal energy quantity and its time variation. The coefficient records the gradient contribution remaining after absorption of the chemotactic term in the second minimal stability estimate.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalSignalEnergy.lean, lines 564-1202, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Filter MeasureTheory Set Topology
open scoped Interval Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
/-- Lifted diagonal pairing `∫(u-u*)(v-v*)`. -/
def intervalDomainMinimalSignalPairingIntegrand
    (u v : ℝ → intervalDomainPoint → ℝ) (uStar vStar s y : ℝ) : ℝ :=
  (intervalDomainLift (u s) y - uStar) *
    (intervalDomainLift (v s) y - vStar)
/-- Pointwise time derivative of the diagonal signal pairing. -/
def intervalDomainMinimalSignalPairingTimeIntegrand
    (u v : ℝ → intervalDomainPoint → ℝ) (uStar vStar s y : ℝ) : ℝ :=
  deriv (fun r => intervalDomainLift (u r) y) s *
      (intervalDomainLift (v s) y - vStar) +
    (intervalDomainLift (u s) y - uStar) *
      deriv (fun r => intervalDomainLift (v r) y) s
/-- The diagonal elliptic pairing as a time profile. -/
def intervalDomainMinimalSignalPairing
    (u v : ℝ → intervalDomainPoint → ℝ) (uStar vStar s : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    intervalDomainMinimalSignalPairingIntegrand u v uStar vStar s y
/-- The strict gradient coefficient left after absorbing the chemotaxis term
in the second minimal formula branch. -/
def minimal2SignalCoefficient
    (p : CM2Params) (uBar vLower : ℝ) : ℝ :=
  p.μ - p.ν * p.χ₀ * uBar / (1 + vLower) ^ p.β
end
end Chemotaxis.Paper3
end


