-- Prove2me | Definitions.hex_a8.hex_72.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityWaveStaticNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityWaveStaticNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:48:19.038695+00:00
-- url     : https://prove2.me/theorems/a872fe40-2ad8-5661-8fbb-6d2c0bd57422
-- title:
--   Travelling-wave bounds with explicit parameter budgets
-- statement:
--   For whole-line profiles $U,V$ and speed $c$, let $A$ denote the wave amplitude bound and $L$ the explicit parameter-dependent bound for $|U'|$. The collection defines bounds $K$, $F$, $R$ and $E$ for the flux $U^mV'$, its spatial derivative, the shifted reaction and $U''$, respectively, by
--   $$
--   K=A^mA^\gamma,\qquad F=mA^{m-1}LA^\gamma+K,\qquad R=A+A(1+A^\alpha),\qquad E=|c|L+A+|\chi|F+R.
--   $$
--   The associated collection of wave assumptions includes the nonnegativity of the unit logarithmic bound and of $L$, $E$, $K$, $F$ and $R$.
--
--   These definitions specify the stationary wave bounds at the explicit parameter values used in the weighted energy estimate.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityWaveStaticNatural.lean, lines 20-71, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_e7.Def_Chemotaxis_Paper1_Theorem12ConcreteBudget
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Uniform bound for the stationary chemotaxis flux `U^m V'`. -/
def waveFluxBound (p : CMParams) : ℝ :=
  (MChi p) ^ p.m * (MChi p) ^ p.γ
/-- Uniform bound for the derivative of the stationary chemotaxis flux. -/
def waveFluxDerivativeBound (p : CMParams) : ℝ :=
  p.m * (MChi p) ^ (p.m - 1) * concreteLu p *
      (MChi p) ^ p.γ +
    (MChi p) ^ p.m * (MChi p) ^ p.γ
/-- Uniform bound for the shifted stationary reaction. -/
def waveShiftedReactionBound (p : CMParams) : ℝ :=
  MChi p + MChi p * (1 + (MChi p) ^ p.α)
/-- Uniform bound for `U''`, obtained from the moving-generator balance. -/
def waveSecondDerivativeBound (p : CMParams) (c : ℝ) : ℝ :=
  |c| * concreteLu p + MChi p +
    |p.χ| * waveFluxDerivativeBound p +
      waveShiftedReactionBound p
/-- All wave-static inputs consumed by the natural weighted-energy producer,
at the canonical explicit budgets. -/
structure WaveStaticNaturalData
    (p : CMParams) (c : ℝ) (U V : ℝ → ℝ) : Prop where
  hBlog : 0 ≤ (1 : ℝ)
  hD : 0 ≤ concreteLu p
  hE : 0 ≤ waveSecondDerivativeBound p c
  hKflux : 0 ≤ waveFluxBound p
  hFD : 0 ≤ waveFluxDerivativeBound p
  hB : 0 ≤ waveShiftedReactionBound p
  hlog : ∀ y, |deriv U y / U y| ≤ (1 : ℝ)
  hUd : ∀ y, |deriv U y| ≤ concreteLu p
  hUdd : ∀ y,
    |deriv (deriv U) y| ≤ waveSecondDerivativeBound p c
  hUddcont : Continuous (deriv (deriv U))
  hflux : ∀ y,
    |wholeLineTravelingWaveFlux p U V y| ≤ waveFluxBound p
  hfluxd : ∀ y,
    |deriv (wholeLineTravelingWaveFlux p U V) y| ≤
      waveFluxDerivativeBound p
  hflux_has : ∀ y, HasDerivAt
    (wholeLineTravelingWaveFlux p U V)
    (deriv (wholeLineTravelingWaveFlux p U V) y) y
  hfluxd_cont : Continuous
    (deriv (wholeLineTravelingWaveFlux p U V))
  hreact : ∀ y,
    |wholeLineCauchyShiftedReaction p U y| ≤
      waveShiftedReactionBound p
  hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U)
  hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
    (fun r : ℝ => movingFrameHeatGradOp c r
      (wholeLineTravelingWaveFlux p U V) x) volume 0 q
end Chemotaxis.Paper1
end
end


