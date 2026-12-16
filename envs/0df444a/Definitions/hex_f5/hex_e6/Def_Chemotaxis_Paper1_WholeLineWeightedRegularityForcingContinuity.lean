-- Prove2me | Definitions.hex_f5.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingContinuity
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityForcingContinuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:21:07.866661+00:00
-- url     : https://prove2.me/theorems/f5e67fb6-be08-5246-af2b-2318ae9b3cac
-- title:
--   Coefficient trajectories for the expanded weighted forcing
-- statement:
--   The coefficient of the weighted population field is $a_2(t,x)+q(t,x)-\eta a_1(t,x)$, where $q$ is the zero-order chemotactic correction. The coefficient of the weighted signal field is the time-independent quantity $a_4(x)-\eta a_3(x)$. At each time the flux expansion $D(t,x)$ uses the current spatial fields $W$, $W_x$, $Z$, and $Z_x$. If $A_{1+\alpha}(t,x)$ is the mean coefficient for the power of degree $1+\alpha$ between the population and its reference profile, the reaction trajectory is $(1-A_{1+\alpha})W$ and the full expanded forcing is
--   $$
--   F(t,x)=-\chi D(t,x)+\bigl(1-A_{1+\alpha}(t,x)\bigr)W(t,x).
--   $$
--
--   These definitions distinguish the time-dependent population coefficient from the static signal coefficient and assemble the flux and reaction contributions into a single forcing trajectory.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingContinuity.lean, lines 23-62, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5f.hex_b6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFluxDerivative
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The dynamic coefficient multiplying the weighted population field in
the expanded chemotactic flux derivative. -/
def weightedFluxPopulationCoefficient
    (p : CMParams) (eta : ℝ) (u v : ℝ → ℝ → ℝ)
    (U : ℝ → ℝ) (t x : ℝ) : ℝ :=
  fluxB2 p u v U t x +
    correctedChemZeroCoefficient p u v U t x -
      eta * fluxB1 p u v t x
/-- The static coefficient multiplying the weighted signal field in the
expanded chemotactic flux derivative. -/
def weightedFluxSignalCoefficient
    (p : CMParams) (eta : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  fluxB4 p U x - eta * fluxB3 p U x
/-- The expanded chemotactic flux derivative, viewed as a time trajectory
of scalar fields. -/
def weightedFluxDerivativeExpandedTrajectory
    (p : CMParams) (eta : ℝ)
    (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W Wx Z Zx : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  weightedFluxDerivativeExpanded p eta u v U
    (W t) (Wx t) (Z t) (Zx t) t x
/-- The reaction part of the exact weighted generator forcing, expressed
as its mean coefficient multiplying the weighted population field. -/
def weightedReactionExpandedTrajectory
    (p : CMParams) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 - meanA (1 + p.α) u U t x) * W t x
/-- The source-faithful expanded generator forcing: the corrected
chemotactic flux derivative plus the reaction mean-coefficient term. -/
def weightedGeneratorForcingExpandedTrajectory
    (p : CMParams) (eta : ℝ)
    (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W Wx Z Zx : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -p.χ * weightedFluxDerivativeExpandedTrajectory
      p eta u v U W Wx Z Zx t x +
    weightedReactionExpandedTrajectory p u U W t x
end Chemotaxis.Paper1
end
end


