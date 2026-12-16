-- Prove2me | Definitions.hex_3e.hex_76.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityWaveStaticBoundedNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityWaveStaticBoundedNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:01:03.373018+00:00
-- url     : https://prove2.me/theorems/3e760331-fc9a-55d8-8c98-c56930257a2a
-- title:
--   Travelling-wave bounds with a prescribed first-derivative budget
-- statement:
--   For whole-line profiles $U,V$, wave speed $c$ and a prescribed global bound $D$ for $|U'|$, define the bounds for the derivative of $U^mV'$ and for $U''$ by
--   $$
--   F_D=mA^{m-1}DA^\gamma+A^mA^\gamma,\qquad E_D=|c|D+A+|\chi|F_D+R,
--   $$
--   where $A$ is the wave amplitude bound and $R=A+A(1+A^\alpha)$ is the shifted reaction bound. The corresponding collection of wave assumptions uses the unit logarithmic bound and includes nonnegativity of $D$, $E_D$, the flux bound $A^mA^\gamma$ and $F_D$.
--
--   These definitions organize the stationary bounds required by the weighted energy estimate without fixing $D$ to a particular parameter formula.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityWaveStaticBoundedNatural.lean, lines 52-97, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a8.hex_72.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityWaveStaticNatural
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Flux-derivative bound obtained from an arbitrary global bound for `U'`. -/
def waveFluxDerivativeBoundOf
    (p : CMParams) (D : ℝ) : ℝ :=
  p.m * (MChi p) ^ (p.m - 1) * D * (MChi p) ^ p.γ +
    (MChi p) ^ p.m * (MChi p) ^ p.γ
/-- Wave second-derivative bound obtained from an arbitrary global bound for
`U'` and the corresponding flux-derivative bound. -/
def waveSecondDerivativeBoundOf
    (p : CMParams) (c D : ℝ) : ℝ :=
  |c| * D + MChi p +
    |p.χ| * waveFluxDerivativeBoundOf p D +
      waveShiftedReactionBound p
/-- Wave-static inputs for the exact-weight energy route, with a derivative
budget selected by compactness rather than the nonzero-sensitivity formula. -/
structure WaveStaticBoundedData
    (p : CMParams) (c : ℝ) (U V : ℝ → ℝ) (D : ℝ) : Prop where
  hBlog : 0 ≤ (1 : ℝ)
  hD : 0 ≤ D
  hE : 0 ≤ waveSecondDerivativeBoundOf p c D
  hKflux : 0 ≤ waveFluxBound p
  hFD : 0 ≤ waveFluxDerivativeBoundOf p D
  hB : 0 ≤ waveShiftedReactionBound p
  hlog : ∀ y, |deriv U y / U y| ≤ (1 : ℝ)
  hUd : ∀ y, |deriv U y| ≤ D
  hUdd : ∀ y,
    |deriv (deriv U) y| ≤ waveSecondDerivativeBoundOf p c D
  hUddcont : Continuous (deriv (deriv U))
  hflux : ∀ y,
    |wholeLineTravelingWaveFlux p U V y| ≤ waveFluxBound p
  hfluxd : ∀ y,
    |deriv (wholeLineTravelingWaveFlux p U V) y| ≤
      waveFluxDerivativeBoundOf p D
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


