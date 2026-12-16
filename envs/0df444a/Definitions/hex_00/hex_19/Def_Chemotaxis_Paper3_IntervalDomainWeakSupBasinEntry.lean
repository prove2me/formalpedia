-- Prove2me | Definitions.hex_00.hex_19.Def_Chemotaxis_Paper3_IntervalDomainWeakSupBasinEntry
-- name    : Chemotaxis_Paper3_IntervalDomainWeakSupBasinEntry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:51:29.943873+00:00
-- url     : https://prove2.me/theorems/00197f6d-cc4c-5ee7-b3f8-8a1f392bf422
-- title:
--   Weak supremum radius for entry into a strong neighborhood
-- statement:
--   For the prescribed chemotaxis parameters, a constant equilibrium $(u_*,v_*)$, a fractional exponent $\sigma$, a smoothing time $T$ and a gap parameter, the bundle defines a weak supremum radius $\delta_*$ using a fixed positive-time smoothing bound and the target strong radius. The exponent choices are $\rho=(\sigma+1)/2$, $\theta=\sigma/\rho$ and $q=1-\theta$. The auxiliary bounds are
--   $$
--   \delta_*\leq \frac{u_*}{16},\qquad \delta_*\leq\frac14.
--   $$
--
--   The radius sets the weak-data threshold intended to give entry into half of the strong neighborhood at the prescribed smoothing time. The two displayed bounds are restrictions on the chosen radius, not a separate entry theorem.
-- source:
--   Chemotaxis/Paper3/IntervalDomainWeakSupBasinEntry.lean, lines 20-81, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5c.hex_5c.Def_Chemotaxis_Paper3_IntervalDomainStrongBootstrap
import Definitions.hex_b7.hex_6a.Def_Chemotaxis_Paper3_IntervalDomainWeakWindowStrongSmoothing
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Explicit weak-data radius which enters half of the strong bootstrap ball
after the fixed smoothing time. -/
def paper3WeakSupBasinDelta
    (p : CM2Params) (sigma uStar vStar T gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) : ℝ :=
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let H := paper3WeakWindowStrongSmoothingBound
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadius
    p sigma uStar vStar gap heq
  min (uStar / 16) (min (1 / 4)
    (((R / 2) / (1 + H ^ theta)) ^ (1 / q) / 8))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakSupBasinDelta_le_equilibrium
    (p : CM2Params) (sigma uStar vStar T gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    paper3WeakSupBasinDelta p sigma uStar vStar T gap heq ≤ uStar / 16 :=
  min_le_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakSupBasinDelta_le_quarter
    (p : CM2Params) (sigma uStar vStar T gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    paper3WeakSupBasinDelta p sigma uStar vStar T gap heq ≤ 1 / 4 :=
  (min_le_right _ _).trans (min_le_left _ _)
end
end Chemotaxis.Paper3
end


