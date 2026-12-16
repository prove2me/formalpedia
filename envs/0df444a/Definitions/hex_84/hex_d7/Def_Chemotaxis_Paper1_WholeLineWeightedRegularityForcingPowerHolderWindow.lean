-- Prove2me | Definitions.hex_84.hex_d7.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderWindow
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderWindow
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:25.757396+00:00
-- url     : https://prove2.me/theorems/84d76441-092f-5649-a831-461aeed8ed6a
-- title:
--   Uniform time modulus constants on a fixed window
-- statement:
--   Let $M$ be the population bound, $H_u$ the population time modulus constant, $B$ the logarithmic bound, and $L_\gamma(M)$ the power Lipschitz constant for exponent $\gamma$ on $[0,M]$. The constants for the sensitivity power $u^{m-1}$ and the mean coefficient of the degree-$m$ power are
--   $$
--   P=\begin{cases}
--   0 & \text{if }m=1,\\
--   H_u^{m-1} & \text{if }m\ne1\text{ and }m<2,\\
--   (m-1)M^{m-2}H_u & \text{if }m\ne1\text{ and }m\ge2,
--   \end{cases}
--   \qquad A=mP.
--   $$
--   The constants for the coefficient of the population derivative, the reaction secant, the logarithmically regularized coefficient, the zero-order chemotactic correction, and the full dynamic population coefficient are defined respectively by
--   $$
--   \begin{aligned}
--   D_1&=m\bigl(L_\gamma(M)H_uM^{m-1}+M^\gamma P\bigr),\\
--   D_R&=(1+\alpha)\alpha M^{\alpha-1}H_u,\\
--   D_2&=mB\bigl(L_\gamma(M)H_u(m+1)M^{m-1}+M^\gamma(A+P)\bigr),\\
--   D_q&=L_\gamma(M)H_umM^{m-1}+M^\gamma A+(m+\gamma)(m+\gamma-1)M^{m+\gamma-2}H_u,\\
--   D_W&=D_2+D_q+|\eta|D_1.
--   \end{aligned}
--   $$
--
--   These definitions specify time modulus constants from fixed window data rather than from a particular pair of times.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingPowerHolderWindow.lean, lines 21-705, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Canonical coefficient for the time modulus of `u^(m-1)`.  Unlike an
existential pairwise witness, this value depends only on the fixed window
bounds. -/
def rpowSensitivityWindowConst
    (p : CMParams) (M Hu : ℝ) : ℝ :=
  if p.m = 1 then 0
  else if p.m < 2 then Hu ^ (p.m - 1)
  else (p.m - 1) * M ^ (p.m - 2) * Hu
/-- Canonical coefficient for the time modulus of `meanA p.m`. -/
def meanASensitivityWindowConst
    (p : CMParams) (M Hu : ℝ) : ℝ :=
  if p.m = 1 then 0
  else if p.m < 2 then p.m * Hu ^ (p.m - 1)
  else p.m * (p.m - 1) * M ^ (p.m - 2) * Hu
/-- Canonical window coefficient for the `b₁` time modulus. -/
def fluxB1TimeWindowConst
    (p : CMParams) (M Hu : ℝ) : ℝ :=
  p.m *
    (rpowLip p.γ M * Hu * M ^ (p.m - 1) +
      M ^ p.γ * rpowSensitivityWindowConst p M Hu)
/-- Canonical window coefficient for the reaction secant modulus. -/
def reactionTimeWindowConst
    (p : CMParams) (M Hu : ℝ) : ℝ :=
  (1 + p.α) * p.α * M ^ (p.α - 1) * Hu
/-- Canonical window coefficient for the logarithmically regularized `b₂`
modulus. -/
def fluxB2TimeWindowConst
    (p : CMParams) (M Hu Blog : ℝ) : ℝ :=
  p.m * Blog *
    (rpowLip p.γ M * Hu * ((p.m + 1) * M ^ (p.m - 1)) +
      M ^ p.γ *
        (meanASensitivityWindowConst p M Hu +
          rpowSensitivityWindowConst p M Hu))
/-- Canonical window coefficient for the corrected zero-order chemotaxis
term. -/
def correctedChemZeroTimeWindowConst
    (p : CMParams) (M Hu : ℝ) : ℝ :=
  rpowLip p.γ M * Hu * (p.m * M ^ (p.m - 1)) +
    M ^ p.γ * meanASensitivityWindowConst p M Hu +
    (p.m + p.γ) * (p.m + p.γ - 1) *
      M ^ (p.m + p.γ - 2) * Hu
/-- Canonical window coefficient for the complete dynamic coefficient
multiplying the weighted population. -/
def weightedFluxPopulationTimeWindowConst
    (p : CMParams) (M eta Hu Blog : ℝ) : ℝ :=
  fluxB2TimeWindowConst p M Hu Blog +
    correctedChemZeroTimeWindowConst p M Hu +
    |eta| * fluxB1TimeWindowConst p M Hu
end Chemotaxis.Paper1
end
end


